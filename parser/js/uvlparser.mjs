// Standalone JavaScript wrapper around uvlparser.wasm (built with
// `zig build -Djs=true`): the Zig UVL pipeline running directly in a
// browser, Node, Deno or Bun -- no Emscripten, WASI or Pyodide.
//
//   import { UvlParser } from "./uvlparser.mjs";
//   const loaded = await UvlParser.load(new URL("./uvlparser.wasm", import.meta.url));
//   const uvl = loaded.value; // check loaded.ok first
//   const cnf = uvl.sourceToCnf(source);
//   if (cnf.ok) use(cnf.value.dimacs, cnf.warnings);
//   else show(cnf.error.message);
//   const recovered = uvl.dimacsToUvl(dimacs, { optimize: true });
//   const fromXml = uvl.anyToUvl(featureIdeXmlText); // format sniffed from content
//
// All text crosses the boundary as UTF-8. No conversion throws: each returns
// `{ ok: true, value, warnings }` or `{ ok: false, error: { code, message } }`,
// with `warnings` a list of `{ code, message }`. `load` does the same. Errors
// and warnings also have `feature` and `line` where those are known.

// Mirrors capi.zig's StatusCode.
const STATUS = {
  1: "lex_error",
  2: "parse_error",
  3: "unknown_feature",
  5: "out_of_memory",
  6: "invalid_input",
  7: "not_boolean",
};

/** A failure the library reports itself, as opposed to a crash. */
class Failure extends Error {
  constructor(code, message, location = {}) {
    super(message);
    this.code = code;
    this.location = location;
  }
}

// Mirrors capi.zig's NonBooleanCounts extern struct (7 x usize == u32 on
// wasm32), field order included.
const COUNT_FIELDS = [
  "cardinalityGroups",
  "constraintAttributes",
  "cardinalityFeatures",
  "attributeRefConstraints",
  "comparisonConstraints",
  "typedFeatures",
  "attributedFeatures",
];

const encoder = new TextEncoder();
const decoder = new TextDecoder("utf-8");

/** Which input format `text` is, by content (same rules as `any2uvl`). */
export function sniffFormat(text) {
  const t = text.trimStart();
  if (t.startsWith("<")) {
    const m = /^(?:<\?[\s\S]*?\?>\s*|<!--[\s\S]*?-->\s*|<!(?!--)[^>]*>\s*)*<(featureModel|extendedFeatureModel|feature_model)[\s>/]/.exec(t);
    if (m) return m[1] === "feature_model" ? "sxfm" : "featureide";
  }
  for (const line of text.split(/\r?\n/)) {
    const s = line.trim();
    if (!s) continue;
    if (s.startsWith("p cnf") || s.startsWith("p sat")) return "dimacs";
    if (s[0] === "c" && (s.length === 1 || s[1] === " ")) continue;
    if (s[0] === ";") continue;
    return s[0] === "(" ? "smt" : "uvl";
  }
  return "uvl";
}

/**
 * The variable names (index = id - 1, unquoted) and the number of clauses of
 * DIMACS text with `c <id> <name>` lines.
 */
function describeDimacs(dimacs) {
  const variables = [];
  let clauses = 0;
  for (const line of dimacs.split("\n")) {
    if (line.startsWith("c ")) {
      const space = line.indexOf(" ", 2);
      variables[Number(line.slice(2, space)) - 1] = line.slice(space + 1).replaceAll('"', "");
    } else if (line.startsWith("p ")) {
      clauses = Number(line.split(" ")[3]);
      break;
    }
  }
  return { variables, clauses };
}

export class UvlParser {
  #x;
  #module;
  #booleanOnly;

  constructor(module, instance, { booleanOnly = false } = {}) {
    this.#module = module;
    this.#booleanOnly = booleanOnly;
    this.#x = instance.exports;
  }

  /**
   * @param {string | URL | Request | Response | BufferSource | WebAssembly.Module} source
   *   where to get uvlparser.wasm: a URL/path (fetch, or fs on Node for
   *   file: URLs and plain paths), raw bytes, a Response, or a compiled Module.
   * @param {{ booleanOnly?: boolean }} [options] `booleanOnly`: every UVL
   *   source that goes into or comes out of this parser must be at the Boolean
   *   level, else the result is a `not_boolean` error.
   * @returns the parser as `value`, or a `load_failed` error. Never rejects.
   */
  static async load(source, options) {
    try {
      return { ok: true, value: await UvlParser.#instantiate(source, options ?? {}), warnings: [] };
    } catch (e) {
      return { ok: false, error: { code: "load_failed", message: String(e?.message ?? e) } };
    }
  }

  static async #instantiate(source, options) {
    let module;
    if (source instanceof WebAssembly.Module) {
      module = source;
    } else if (source instanceof ArrayBuffer || ArrayBuffer.isView(source)) {
      module = await WebAssembly.compile(source);
    } else if (typeof Response !== "undefined" && source instanceof Response) {
      module = await WebAssembly.compileStreaming(source);
    } else if (typeof process !== "undefined" && process.versions?.node && !/^https?:/.test(String(source))) {
      const { readFile } = await import("node:fs/promises");
      const { fileURLToPath } = await import("node:url");
      const path = source instanceof URL || String(source).startsWith("file:") ? fileURLToPath(source) : String(source);
      module = await WebAssembly.compile(await readFile(path));
    } else {
      module = await WebAssembly.compileStreaming(fetch(source));
    }
    const instance = await WebAssembly.instantiate(module, {});
    return new UvlParser(module, instance, options);
  }

  // -- plumbing -----------------------------------------------------------

  get #mem() {
    return new Uint8Array(this.#x.memory.buffer);
  }

  #fail(rc) {
    const p = this.#x.uvl_last_error();
    const mem = this.#mem;
    let end = p;
    while (mem[end] !== 0) end++;
    const msg = decoder.decode(mem.subarray(p, end));
    const code = STATUS[rc] ?? "internal";
    throw new Failure(code, msg || code.replaceAll("_", " "), this.#json("uvl_error_location") ?? {});
  }

  /** Copies a result buffer out of wasm memory and releases it. */
  #take(scratch) {
    const view = new DataView(this.#x.memory.buffer);
    const ptr = view.getUint32(scratch, true);
    const len = view.getUint32(scratch + 4, true);
    const text = decoder.decode(this.#mem.subarray(ptr, ptr + len));
    this.#x.uvl_free_buffer(ptr, len);
    return text;
  }

  /** The JSON an export hands out through two result pointers, or null. */
  #json(name) {
    const scratch = this.#x.uvl_alloc(8);
    if (!scratch) return null;
    try {
      return this.#x[name](scratch, scratch + 4) === 0 ? JSON.parse(this.#take(scratch)) : null;
    } finally {
      this.#x.uvl_free_buffer(scratch, 8);
    }
  }

  /** Runs a converter whose UVL output is then read: not the caller's text. */
  #generate(name, text, extra) {
    const { out } = this.#call(name, text, extra);
    this.#x.uvl_input_lines_off();
    return out;
  }

  /** `source`, after the `booleanOnly` gate. */
  #gate(source) {
    if (this.#booleanOnly) this.#call("uvl_check_boolean", source);
    return source;
  }

  /** Runs one conversion and turns its outcome into a result object. */
  #result(convert) {
    try {
      this.#x.uvl_clear_warnings();
      const value = convert();
      return { ok: true, value, warnings: this.#json("uvl_warnings") ?? [] };
    } catch (e) {
      if (e instanceof Failure) return { ok: false, error: { code: e.code, message: e.message, ...e.location } };
      // A trap or stack overflow leaves the instance in an unknown state:
      // replace it, so that the next call works.
      this.#x = new WebAssembly.Instance(this.#module, {}).exports;
      return { ok: false, error: { code: "internal", message: `the converter crashed: ${e?.message ?? e}` } };
    }
  }

  /**
   * Stages `text` in wasm memory, calls `fn(srcPtr, srcLen, ...extra, outPtr,
   * outLen, ...tail)` with `out*` pointing at a scratch block, and returns
   * the decoded result text (plus the scratch block for callers that read more).
   */
  #call(name, text, extra = [], withCounts = false, limits = {}) {
    const x = this.#x;
    const { maxClauses = 0, maxInstances = 0, risky = true } = limits;
    if ((maxClauses || maxInstances) && !risky) {
      throw new Failure("invalid_option", "maxClauses and maxInstances raise limits of risky conversions: they need risky: true");
    }
    x.uvl_set_limits(maxClauses, maxInstances);
    const bytes = encoder.encode(text);
    const srcPtr = x.uvl_alloc(Math.max(bytes.length, 1));
    const scratchLen = 8 + COUNT_FIELDS.length * 4;
    const scratch = x.uvl_alloc(scratchLen);
    if (!srcPtr || !scratch) {
      if (srcPtr) x.uvl_free_buffer(srcPtr, Math.max(bytes.length, 1));
      if (scratch) x.uvl_free_buffer(scratch, scratchLen);
      throw new Failure("out_of_memory", "out of memory");
    }
    try {
      this.#mem.set(bytes, srcPtr);
      const args = [srcPtr, bytes.length, ...extra, scratch, scratch + 4];
      if (withCounts) args.push(scratch + 8);
      const rc = x[name](...args);
      if (rc !== 0) this.#fail(rc);
      const out = this.#take(scratch);
      const view = new DataView(x.memory.buffer);
      let counts;
      if (withCounts) {
        counts = {};
        COUNT_FIELDS.forEach((f, i) => (counts[f] = view.getUint32(scratch + 8 + i * 4, true)));
      }
      return { out, counts };
    } finally {
      x.uvl_free_buffer(srcPtr, Math.max(bytes.length, 1));
      x.uvl_free_buffer(scratch, scratchLen);
    }
  }

  // -- UVL -> CNF / SMT -----------------------------------------------------

  /**
   * UVL source -> DIMACS CNF text, plus counts of the non-Boolean constructs
   * that were dropped (or converted, with `conversion`).
   */
  sourceToCnf(source, options) {
    return this.#result(() => {
      const { simplify = false, noSsr = false, conversion = false, risky = false, maxClauses = 0, maxInstances = 0 } = options ?? {};
      const { out, counts } = this.#call(
        "uvl_source_to_cnf", this.#gate(source), [simplify ? 1 : 0, noSsr ? 1 : 0, (conversion ? 1 : 0) | (risky ? 2 : 0)], true, { maxClauses, maxInstances, risky });
      return { dimacs: out, ...describeDimacs(out), nonBoolean: counts };
    });
  }

  /** UVL source -> SMT-LIB 2 text (supports the full language level). */
  sourceToSmt(source, options) {
    return this.#result(() => {
      const { risky = false, maxInstances = 0 } = options ?? {};
      return this.#call("uvl_source_to_smt", this.#gate(source), [risky ? 1 : 0], false, { maxInstances, risky }).out;
    });
  }

  // -- the model as JSON ----------------------------------------------------

  /** UVL source -> the whole model as a plain object. */
  parse(source) {
    return this.#result(() => this.#parse(source));
  }

  /** FeatureIDE XML -> the same model object. */
  parseFeatureide(xml) {
    return this.#result(() => this.#parse(this.#generate("uvl_featureide_to_uvl", xml)));
  }

  /** SXFM (S.P.L.O.T.) -> the same model object. */
  parseSxfm(sxfm) {
    return this.#result(() => this.#parse(this.#generate("uvl_sxfm_to_uvl", sxfm)));
  }

  /** A model object, as `parse` returns it, -> UVL source. */
  toUvl(model) {
    return this.#result(() => {
      this.#x.uvl_input_lines_off(); // a model has no lines
      return this.#gate(this.#call("uvl_json_to_uvl", JSON.stringify(model)).out);
    });
  }

  #parse(source) {
    return JSON.parse(this.#call("uvl_source_to_json", this.#gate(source)).out);
  }

  // -- anything -> UVL ------------------------------------------------------

  /** DIMACS CNF -> recovered UVL. */
  dimacsToUvl(dimacs, options) {
    return this.#result(() => {
      const { optimize = false, byName = false } = options ?? {};
      return this.#gate(this.#generate("uvl_dimacs_to_uvl", dimacs, [optimize ? 1 : 0, byName ? 1 : 0]));
    });
  }

  /** SMT-LIB 2 (the dialect `sourceToSmt` writes) -> recovered UVL. */
  smtToUvl(smt, options) {
    return this.#result(() => {
      const { optimize = false, byName = false } = options ?? {};
      return this.#gate(this.#generate("uvl_smt_to_uvl", smt, [optimize ? 1 : 0, byName ? 1 : 0]));
    });
  }

  /** FeatureIDE XML -> UVL (direct conversion). */
  featureideToUvl(xml) {
    return this.#result(() => this.#gate(this.#generate("uvl_featureide_to_uvl", xml)));
  }

  /** SXFM (S.P.L.O.T.) -> UVL (direct conversion). */
  sxfmToUvl(sxfm) {
    return this.#result(() => this.#gate(this.#generate("uvl_sxfm_to_uvl", sxfm)));
  }

  // -- UVL -> FeatureIDE XML / SXFM (the `uvl2old` tool) ---------------------

  /**
   * UVL -> FeatureIDE XML (Boolean level + scalar attributes). Group
   * cardinalities are only encoded, as constraints, with `conversion`; a
   * group mixed with other children is an error.
   */
  uvlToFeatureide(source, options) {
    return this.#result(() => {
      const { conversion = false, risky = false, maxClauses = 0, maxInstances = 0 } = options ?? {};
      return this.#call("uvl_uvl_to_featureide", this.#gate(source), [(conversion ? 1 : 0) | (risky ? 2 : 0)], false, { maxClauses, maxInstances, risky }).out;
    });
  }

  /** UVL -> SXFM (S.P.L.O.T.); group cardinalities are native. */
  uvlToSxfm(source, options) {
    return this.#result(() => {
      const { conversion = false, risky = false, maxClauses = 0, maxInstances = 0 } = options ?? {};
      return this.#call("uvl_uvl_to_sxfm", this.#gate(source), [(conversion ? 1 : 0) | (risky ? 2 : 0)], false, { maxClauses, maxInstances, risky }).out;
    });
  }

  /**
   * Like the `any2uvl` CLI: sniffs DIMACS / SMT-LIB 2 / FeatureIDE XML /
   * SXFM from the content and converts. UVL text is returned unchanged.
   */
  anyToUvl(text, opts) {
    if (typeof text !== "string") {
      return { ok: false, error: { code: "invalid_input", message: "the input must be a string" } };
    }
    switch (sniffFormat(text)) {
      case "dimacs": return this.dimacsToUvl(text, opts);
      case "smt": return this.smtToUvl(text, opts);
      case "featureide": return this.featureideToUvl(text);
      case "sxfm": return this.sxfmToUvl(text);
      default: return this.#result(() => this.#gate(text));
    }
  }
}
