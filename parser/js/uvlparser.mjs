// Standalone JavaScript wrapper around uvlparser.wasm (built with
// `zig build -Djs=true`): the Zig UVL pipeline running directly in a
// browser, Node, Deno or Bun -- no Emscripten, WASI or Pyodide.
//
//   import { UvlParser } from "./uvlparser.mjs";
//   const uvl = await UvlParser.load(new URL("./uvlparser.wasm", import.meta.url));
//   const { dimacs } = uvl.sourceToCnf(source);
//   const recovered = uvl.dimacsToUvl(dimacs, { optimize: true });
//   const fromXml = uvl.anyToUvl(featureIdeXmlText); // format sniffed from content
//
// All text crosses the boundary as UTF-8. Every method throws an `Error`
// carrying the library's own message (`uvl_last_error`) on failure.

const STATUS = {
  1: "lex error",
  2: "parse error",
  3: "unknown feature",
  5: "out of memory",
  6: "invalid input",
};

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

export class UvlParser {
  #x;

  constructor(instance) {
    this.#x = instance.exports;
  }

  /**
   * @param {string | URL | Request | Response | BufferSource | WebAssembly.Module} source
   *   where to get uvlparser.wasm: a URL/path (fetch, or fs on Node for
   *   file: URLs and plain paths), raw bytes, a Response, or a compiled Module.
   */
  static async load(source) {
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
    return new UvlParser(instance);
  }

  // -- plumbing -----------------------------------------------------------

  get #mem() {
    return new Uint8Array(this.#x.memory.buffer);
  }

  #fail(rc, fn) {
    const p = this.#x.uvl_last_error();
    const mem = this.#mem;
    let end = p;
    while (mem[end] !== 0) end++;
    const msg = decoder.decode(mem.subarray(p, end));
    const err = new Error(msg || `${fn}: ${STATUS[rc] ?? "error"} (${rc})`);
    err.code = rc;
    throw err;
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
      throw new Error("maxClauses and maxInstances raise limits of risky conversions: they need risky: true");
    }
    x.uvl_set_limits(maxClauses, maxInstances);
    const bytes = encoder.encode(text);
    const srcPtr = x.uvl_alloc(Math.max(bytes.length, 1));
    const scratchLen = 8 + COUNT_FIELDS.length * 4;
    const scratch = x.uvl_alloc(scratchLen);
    if (!srcPtr || !scratch) {
      if (srcPtr) x.uvl_free_buffer(srcPtr, Math.max(bytes.length, 1));
      if (scratch) x.uvl_free_buffer(scratch, scratchLen);
      throw new Error(`${name}: out of memory`);
    }
    try {
      this.#mem.set(bytes, srcPtr);
      const args = [srcPtr, bytes.length, ...extra, scratch, scratch + 4];
      if (withCounts) args.push(scratch + 8);
      const rc = x[name](...args);
      if (rc !== 0) this.#fail(rc, name);
      const view = new DataView(x.memory.buffer);
      const outPtr = view.getUint32(scratch, true);
      const outLen = view.getUint32(scratch + 4, true);
      const out = decoder.decode(this.#mem.subarray(outPtr, outPtr + outLen));
      x.uvl_free_buffer(outPtr, outLen);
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

  /** The wasm module cannot write to stderr, so this warns in its place. */
  #warnUnsupported(source) {
    for (const m of source.matchAll(/[{,]\s*(?!constraints\b)("[^"\n]*"|\w+)\s+\[/g)) {
      console.warn(`uvlparser: vector attributes are not supported: '${m[1]}' is dropped; a constraint naming it is an error`);
    }
    for (const m of source.matchAll(/[{,]\s*("[^"\n]*"|\w+)\s+\{/g)) {
      console.warn(`uvlparser: nested attributes are not supported: '${m[1]}' is kept as written, but is left out of SMT-LIB and CNF and a constraint naming it is an error`);
    }
    if (/^imports\b/m.test(source)) {
      console.warn(
        "uvlparser: imports and namespaces are not supported: imported models " +
        "are not loaded, so their features have no subtree and their constraints are missing");
    }
  }

  // -- UVL -> CNF / SMT -----------------------------------------------------

  /**
   * UVL source -> DIMACS CNF text, plus counts of the non-Boolean constructs
   * that were dropped (or converted, with `conversion`).
   */
  sourceToCnf(source, { simplify = false, noSsr = false, conversion = false, risky = false, maxClauses = 0, maxInstances = 0 } = {}) {
    this.#warnUnsupported(source);
    const { out, counts } = this.#call(
      "uvl_source_to_cnf", source, [simplify ? 1 : 0, noSsr ? 1 : 0, (conversion ? 1 : 0) | (risky ? 2 : 0)], true, { maxClauses, maxInstances, risky });
    return { dimacs: out, nonBoolean: counts };
  }

  /** UVL source -> SMT-LIB 2 text (supports the full language level). */
  sourceToSmt(source, { risky = false, maxInstances = 0 } = {}) {
    this.#warnUnsupported(source);
    return this.#call("uvl_source_to_smt", source, [risky ? 1 : 0], false, { maxInstances, risky }).out;
  }

  // -- anything -> UVL ------------------------------------------------------

  /** DIMACS CNF -> recovered UVL. */
  dimacsToUvl(dimacs, { optimize = false, byName = false } = {}) {
    return this.#call("uvl_dimacs_to_uvl", dimacs, [optimize ? 1 : 0, byName ? 1 : 0]).out;
  }

  /** SMT-LIB 2 (the dialect `sourceToSmt` writes) -> recovered UVL. */
  smtToUvl(smt, { optimize = false, byName = false } = {}) {
    return this.#call("uvl_smt_to_uvl", smt, [optimize ? 1 : 0, byName ? 1 : 0]).out;
  }

  /** FeatureIDE XML -> UVL (direct conversion). */
  featureideToUvl(xml) {
    return this.#call("uvl_featureide_to_uvl", xml).out;
  }

  /** SXFM (S.P.L.O.T.) -> UVL (direct conversion). */
  sxfmToUvl(sxfm) {
    return this.#call("uvl_sxfm_to_uvl", sxfm).out;
  }

  // -- UVL -> FeatureIDE XML / SXFM (the `uvl2old` tool) ---------------------

  /**
   * UVL -> FeatureIDE XML (Boolean level + scalar attributes). Group
   * cardinalities are only encoded, as constraints, with `conversion`; a
   * group mixed with other children throws.
   */
  uvlToFeatureide(source, { conversion = false, risky = false, maxClauses = 0, maxInstances = 0 } = {}) {
    this.#warnUnsupported(source);
    return this.#call("uvl_uvl_to_featureide", source, [(conversion ? 1 : 0) | (risky ? 2 : 0)], false, { maxClauses, maxInstances, risky }).out;
  }

  /** UVL -> SXFM (S.P.L.O.T.); group cardinalities are native. */
  uvlToSxfm(source, { conversion = false, risky = false, maxClauses = 0, maxInstances = 0 } = {}) {
    this.#warnUnsupported(source);
    return this.#call("uvl_uvl_to_sxfm", source, [(conversion ? 1 : 0) | (risky ? 2 : 0)], false, { maxClauses, maxInstances, risky }).out;
  }

  /**
   * Like the `any2uvl` CLI: sniffs DIMACS / SMT-LIB 2 / FeatureIDE XML /
   * SXFM from the content and converts. UVL text is returned unchanged.
   */
  anyToUvl(text, opts = {}) {
    switch (sniffFormat(text)) {
      case "dimacs": return this.dimacsToUvl(text, opts);
      case "smt": return this.smtToUvl(text, opts);
      case "featureide": return this.featureideToUvl(text);
      case "sxfm": return this.sxfmToUvl(text);
      default: return text;
    }
  }
}
