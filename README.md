<img src="https://raw.githubusercontent.com/OBDDimal/uvllang/main/logo.svg" alt="uvllang" width="100%" />

# uvllang

A toolkit for the Universal Variability Language (UVL). Supports conversion to CNF (DIMACS), SMT-LIB 2, and recovery of UVL models from DIMACS/SMT-LIB files, including heuristic hierarchy recovery.

`uvl2cnf`, `uvl2smt`, `uvl2uvl`, `any2uvl`, and `uvl2old` are native Zig binaries. The Python API (`UVL(...)`) defaults to the same Zig backend, and also supports seperate Lark and ANTLR4 backends (`backend="lark"`/`"antlr"`). The ANTLR4 grammar is derived from the [official grammar](https://github.com/Universal-Variability-Language/uvl-parser).


## Installation

```bash
pip install uvllang

# With Lark parser support (backend="lark" in the Python API)
pip install uvllang[lark]

# With ANTLR parser support (backend="antlr" in the Python API)
pip install uvllang[antlr]
```

`pip install uvllang` ships prebuilt binaries, installing from a source checkout (`pip install .` or `pip install -e .`) compiles them via `zig build` automatically and puts `uvl2cnf`/`uvl2uvl`/`uvl2smt`/`any2uvl`/`uvl2old` on PATH - the [Zig toolchain](https://ziglang.org/download/) just needs to be installed first. Running the binaries straight out of a checkout without installing anything needs a manual building and linking.


## CLI tools

### `uvl2cnf`: UVL to DIMACS CNF

A native binary (`parser/zig-out/bin/uvl2cnf`, built by `zig build` in `parser/`).

```bash
uvl2cnf model.uvl                      # writes model.dimacs
uvl2cnf model.uvl output.dimacs        # explicit output path
uvl2cnf model.uvl -v                   # also print feature/constraint/variable/clause counts

# convert constructs above the Boolean level instead of dropping them
uvl2cnf --conversion model.uvl    

# ...including those that might grow exponentially
uvl2cnf --conversion --risky model.uvl 

# fail instead of warning when a construct above the Boolean level would be dropped
uvl2cnf --loud model.uvl      

# run subsumption elimination + self-subsuming resolution over the output clause set
uvl2cnf --simplify model.uvl          

# ...or subsumption elimination only
uvl2cnf --simplify --no-ssr model.uvl  
```

For Lark/ANTLR specifically (e.g. cross-checking against this backend), use the Python API instead: `UVL(from_file="model.uvl", backend="lark").to_cnf()`.

Only the plain **Boolean** language level is supported for CNF conversion, identically across all three backends - see [Non-Boolean constructs](#non-boolean-constructs) below for exactly what's affected and how `--conversion`/`--loud` change the behavior.

### `uvl2smt`: UVL to SMT-LIB 2

A native binary (`parser/zig-out/bin/uvl2smt`), unlike `uvl2cnf` not restricted to the plain Boolean level: numeric comparisons, aggregate functions (`sum`/`avg`/`len`/`floor`/`ceil`, including the 2-argument scoped form `sum(Attr, Feature)`), and typed (`String`/`Integer`/`Real`) features are all represented. Group cardinalities are encoded, so is [feature cardinality](#feature-cardinality). Feature-local `constraint`/`constraints` attributes are always included too (unconditionally, alongside the top-level `constraints` block).

```bash
uvl2smt model.uvl                 # writes model.smt2
uvl2smt model.uvl output.smt2
uvl2smt model.uvl -v              # also print feature/constraint counts and output size
uvl2smt model.uvl --risky         # also expand feature cardinalities above 1
```

Lark/ANTLR-backed SMT generation is available through `UVL(backend="lark"/"antlr").to_smt()`.


### `uvl2uvl`: UVL to UVL, redundant constraints removed

A native binary (`parser/zig-out/bin/uvl2uvl`) that writes a semantically equivalent UVL model back out, keeping the input's feature hierarchy exactly as-is while dropping any cross-tree constraint that's entirely subsumed by the hierarchy and the other constraints - every surviving constraint is emitted verbatim, and types, attributes and cardinalities are kept. With a feature cardinality above 1 no constraint is dropped.

```bash
uvl2uvl model.uvl                 # writes model_reduced.uvl
uvl2uvl model.uvl output.uvl      # explicit output path
uvl2uvl model.uvl -v              # also print feature/constraint counts
```

> **Note:** We plan to support bidirectional language-level conversion within `uvl2uvl` in v0.6.0 (~ March '27)


### `any2uvl`: DIMACS CNF, SMT-LIB 2, FeatureIDE XML, or SXFM to UVL

A native binary (`parser/zig-out/bin/any2uvl`) that recovers a UVL feature model from either a DIMACS CNF file or an `.smt2` file written by `uvl2smt` (input format is detected from content, only the SMT subset of UVL is supported). Hierarchy is reconstructed via a spanning-tree heuristic, remaining clauses (or any assert that isn't a pure Boolean formula over declared features in SMT) become cross-tree constraints. The output is always logically equivalent to the input regardless of hierarchy-recovery quality. 

> **Info:**: For now (until v0.6.0), we only support "legacy" feature-model that do not mix mandatory/optional children with children in or- and alternative-groups. Therefore, a recovered feature has at most one group, where the input had more, the others are written as constraints. Logically equivalence is preserved.

**FeatureIDE XML** (`<featureModel>`/`<extendedFeatureModel>`) and **SXFM** (S.P.L.O.T., `<feature_model>`) files are detected by content as well. They already contain the hierarchy, so nothing is recovered: the tree is converted directly (`--optimize`/`--byname` are ignored). Group cardinalities in SXFM that mean `or`/`alternative` become those groups, other ranges become a UVL group cardinality (e.g., `[2..3]`). FeatureIDE `abstract` is kept as `{abstract}` and `<attribute>`s that carry a value as UVL attributes. Hidden flags, descriptions, properties, and tags are dropped. A group must be the only thing under its feature, so SXFM that puts a group next to other children, or has several groups on one feature, is rejected with an error naming the feature. Feature names must be unique: a repeated SXFM display name is an error, even if the IDs differ.

> **Info:** Subject to change with the changes in v0.6.0

```bash
any2uvl model.dimacs              # writes model_recovered.uvl
any2uvl model.smt2 output.uvl     # SMT-LIB input works the same way
any2uvl model.xml                 # FeatureIDE XML (or an SXFM file) -> UVL
any2uvl --optimize model.dimacs   # run CTC-reduction optimiser after recovery
any2uvl --byname model.dimacs     # break hierarchy tie-breaks by feature name similarity
any2uvl -v model.dimacs           # also print statistics
```

The `--optimize` pass groups features that share common implied parents and moves them into the hierarchy, reducing cross-tree constraints where valid.

`--byname` affects the initial spanning-tree construction: when two candidate parents are at equal depth, the one whose name is most similar to the child (by edit-distance ratio) wins. Combine with `--optimize` for best results.

For SMT-LIB input, a non-Boolean assert (an arithmetic constraint, an attribute-value binding) is preserved as a residual UVL constraint when it has a UVL constraint-syntax equivalent, the small slice that doesn't (`ite`, `to_int`, `str.len` - mainly `uvl2smt`'s own aggregate-function expansions) is dropped with a warning rather than emitted as invalid UVL.


## Python API

```python
from uvllang import UVL

# from_file accepts UVL, DIMACS, or SMT-LIB 2 -- the format is detected
# from the file's content. DIMACS/SMT inputs are recovered via any2uvl - FeatureIDE XML/SXFM are converted.
model = UVL(from_file="model.uvl")

# CNF (uvl2cnf) - written straight to a DIMACS file
model.to_dimacs("output.dimacs")
cnf = model.to_cnf()  # or as a PySAT CNF object

# SMT-LIB 2 (uvl2smt) - returns text, or writes a file if given a path
smt = model.to_smt()
model.to_smt("output.smt2")

# UVL text - the source verbatim, or the recovery output for a
# CNF/SMT-derived model
uvl_text = model.to_uvl()
model.to_file("output.uvl")

# any2uvl recovery: from a DIMACS/SMT file (from_file), or directly from a
# pysat.formula.CNF-like object (from_cnf)
recovered = UVL(from_file="model.dimacs", optimize=True, by_name=True)
recovered = UVL(from_cnf=cnf)

# e.g. DIMACS -> UVL in two lines:
UVL(from_file="model.dimacs").to_file("model.uvl")

# Inspecting the model
model.num_features    # int
model.num_constraints # int
model.features        # ["Root", "ChildA", ...], document order
model.constraints      # ["A => B", ...] (boolean_constraints + arithmetic_constraints)
model.feature_tree     # nested dict, rooted at the model's root feature:
                        #   {"name": ..., "mandatory": [...], "optional": [...],
                        #    "groups": [{"type": "or"/"xor"/..., "members": [...]}, ...]}
                        # each entry in "mandatory"/"optional"/a group's "members" shaped
                        # the same way. None if the model has no root feature
```

## Type keywords as names

`Boolean`, `Integer`, `Real` and `String` are common feature names. Where no type can stand, they are read as names, in all backends, and written back quoted: a feature `Integer`, an attribute key, or `A => String` in a constraint. `Integer x` is still a typed feature. Every other keyword has to be quoted to be a name. Upstream UVL rejects these names without quotes.

## Non-Boolean Constructs

CNF conversion (`uvl2cnf`, `UVL.to_cnf()`/`to_dimacs()`) typically only supports the plain **Boolean** language level, identically across all three backends. Everything above that level falls into one of three tiers:

- **Tier 1**
  - group cardinality (`[i..j]` groups)
  - feature-local `{constraint ...}`/`{constraints [...]}` attributes
  - [feature cardinality](#feature-cardinality) above 1 - only encoded with `--conversion --risky`
- **Tier 2 - Not encodable constraints:**
  - a constraint referencing a feature attribute (e.g. `Feature.attr > 3`)
  - a constraint containing a numeric comparison
- **Tier 3 - Metadata:**
  - typed (`String`/`Integer`/`Real`) features - the type itself is ignored for CNF purposes
  - value attributes on features - ignored for CNF purposes

`uvl2cnf` always warns about all three tiers and continues regardless of flags. `UVL.to_cnf()`/`to_dimacs()` raise `NonBooleanConstructError` by default for Tier 1 and Tier 2 (Tier 3 only ever warns), unless you pass `drop_non_boolean=True` to `UVL(...)`. `uvl2cnf --loud` mirrors this exactly: it exits nonzero instead of only warning, under the same rules.

`--conversion` (CLI) / `conversion=True` (Python API, all three backends) converts instead of dropping: feature-local constraints become ordinary constraints, comparisons over attributes (whose values are constants) are evaluated, and cardinalities are encoded. No variables are added except for feature clones. What can grow exponentially also needs `--risky` / `risky=True`, and is refused with an error otherwise:

| Construct | Needs |
|---|---|
| feature-local constraints, feature cardinality up to 1 | `--conversion` |
| comparisons naming attributes directly (`A.P < 5`) | `--conversion` |
| group cardinality | `--conversion --risky` |
| feature cardinality above 1 | `--conversion --risky` |
| `sum` / `avg` | `--conversion --risky` |

Enumerations are capped, and exceeding a cap is an error naming the construct. `--max-clauses <n>` raises the clauses one group or constraint may need (default 100,000, `sum`/`avg` may explore twice as many partial selections), `--max-instances <n>` the features feature cardinality may expand to (default 10,000, with ten times as many constraint copies). Both need `--risky`, and exist for `uvl2cnf` (`max_clauses=`/`max_instances=` in `UVL(...)`, `maxClauses`/`maxInstances` in JS), `uvl2smt` (`--max-instances`) and `uvl2old` (`--max-clauses`, `--max-instances`). Constraints on the value of a typed feature cannot be expressed in CNF and are still dropped with a warning.

`to_smt()` / `uvl2smt` encode all of the above, only feature cardinality above 1 needs `--risky`. `uvl2old --conversion` needs `--risky` for group cardinalities.

### Comparisons and unselected features

A comparison holds only if every feature it names is selected: `A.P < 5` means "`A` is selected and `A.P < 5`". The same applies to the value of a typed feature, `len(...)` and Boolean attributes.

- `A.P < 5` therefore forces `A`. To restrict `A` only when it is selected, write `A => A.P < 5`.
- `!(A.P < 5)` holds without `A`, `A.P >= 5` does not.
- `sum` ranges over the selected features and is 0 over none. A comparison on the `avg` of none is false.

A constraint naming an unknown feature or attribute is an error (with `imports`, only a warning).

### Feature cardinality

The semantics follow Benavides et al., "UVL: Feature modelling with the universal variability language", JSS 2025, Section 5.2.

For `F cardinality [m..n]`:

- The cardinality replaces `mandatory`/`optional`: `[0..1]` is optional, `[1..1]` mandatory. A member of an `or`, `alternative` or `[i..j]` group stays a member.
- For `n > 1`, `F` means "at least one instance" and gets the clones `F@1` to `F@n`, each with its own copy of the subtree (`A@1`). Clones fill up in order (`F@2 => F@1`).
- A constraint on cloned features applies to every selected instance (`A@1 => B@1`, ...).
- If it also mentions features outside the clones, it must additionally hold with each inner feature read as "selected in some instance": with `A` inside `F`, `X => A` requires an `A`, and one in every instance of `F`. A helper feature named `A` stands for this.
- `sum`/`avg` range over all instances.
- An attribute named from outside its instance (`A.P > 1`) requires some selected instance of `A`.

The expansion grows with `n`, multiplied by nesting, models above 10,000 features (`--max-instances`) are rejected, as are `[m..*]`, the value of a cloned typed feature used outside its instance, and an aggregate scoped to a feature inside a cloned subtree. Expanding needs `--risky`. Without `--conversion`, `uvl2cnf` only applies the `n <= 1` cases.

Names are checked up front: a feature name that clashes with a generated one (`F@1`), or two names that are the same once quotes are removed (`F` and `"F"`), is an error in every tool, whether or not the clones are expanded. `UVL.features` lists the names as written in the model, not the clones and helper features the CNF and SMT-LIB output add (there can be very many).

### Attributes that are not supported

Constructs seen in published models but without a defined meaning in constraints are reported with a warning: vector attributes (`A {sizes [1, 2, 3]}`) are dropped, nested attributes (`A {dim {width 4}}`) are kept as written text (`uvl2uvl` writes them back) but left out of SMT-LIB and CNF. A constraint naming either is an error. A number on its own (`A.n + 1`, `B => A.n` with a numeric `A.n`) is no constraint either: this is an error in every tool.

## CNF Clause-Set Simplification

`uvl2cnf --simplify` / `UVL.to_cnf(simplify=True)` runs a global simplification pass over the generated clause set, to a fixpoint: **subsumption elimination** (a clause entirely implied by a shorter one already present is removed) and **self-subsuming resolution / strengthening** (a clause is rewritten to drop a literal made redundant by another clause). Both are exact logical-equivalence transformations and maintain the solution space. Pass `--no-ssr` / `no_ssr=True` alongside `--simplify` / `simplify=True` to keep subsumption elimination only.

Both transformations may remove or rewrite the plain 2-literal clause `{-child, parent}` a mandatory/optional relationship produces (e.g., if `parent` turns out to be forced true unconditionally by other clauses, that clause is subsumed by the unit clause `{parent}` and dropped - the implication still holds logically, just not as a literal clause anymore). `any2uvl`'s hierarchy reconstruction finds parent/child edges by pattern-matching exactly that literal shape, so it silently loses the edge (turning it into an ordinary cross-tree constraint instead - the recovered model is still logically equivalent, just with a worse hierarchy). 

`UVL.to_cnf()` defaults to the same unsimplified behavior as the CLI, so the Python API and `uvl2cnf` produce the same clause set for the same input unless the caller explicitly opts in on both sides.

### uvl2old: UVL to FeatureIDE XML or SXFM

The inverse of `any2uvl`'s XML/SXFM support: writes the Boolean part of a UVL model as [FeatureIDE](https://featureide.github.io/) XML or SXFM ([S.P.L.O.T.](http://www.splot-research.org/)).

```bash
uvl2old model.uvl                    # -> model.xml (FeatureIDE)
uvl2old model.uvl -f sxfm            # -> model.sxfm
uvl2old model.uvl out.sxfm           # format from the extension
```

Group cardinalities (`[a..b]`) are kept natively in SXFM (`:g [a,b]`). FeatureIDE XML, and FeatJAR, its successor, have no such construct, so the same rule as `uvl2cnf` applies: nothing is encoded implicitly. The bound is dropped with a warning unless `--conversion` is given, which, together with `--risky`, encodes it as ordinary constraints. A group must be the only thing under its feature: combining it with mandatory/optional children, or with another group, is an error for both formats. `{abstract}` is preserved, and so are plain scalar attributes (`{Price 3.5, Name 'x', On true}`), which are written the way FeatJAR does, as `<property namespace data-type key value/>` (`any2uvl` also reads FeatureIDE's `<attribute name type value/>`), `unit`, `configurable`, and `recursive` have no UVL counterpart, and declarations without a value are skipped. Feature cardinality `[0..1]` and `[1..1]` become optional and mandatory, larger ones are written as clones (`F@1`, `F@2`, ...) with `--conversion --risky` (limits: `--max-instances`) and dropped with a warning otherwise. Typed features and arithmetic/attribute constraints are dropped with a warning. From Python: `UVL.to_featureide(path=None)` / `UVL.to_sxfm(path=None)`, from JS: `uvlToFeatureide()` / `uvlToSxfm()`.

The XML/SXFM readers and writers are tested by `any2uvl` -> `uvl2old` -> `any2uvl` round trips, compared by DIMACS equivalence, on hand-written models and on real ones in `tests/data/` plus `examples/automotive01.uvl`.

## Building from source

Requires Zig **0.17** or newer (`parser/build.zig.zon`). Optimize modes are spelled `debug`/`safe`/`fast`/`small` (`-Doptimize=small`) - the default is `fast`.

## Standalone JavaScript / WebAssembly

Independent of Pyodide, the same C ABI can be built as a self-contained `wasm32-freestanding` module (no Emscripten, WASI or libc) for browsers, Node, Deno and Bun, together with a small ES-module wrapper:

```bash
cd parser
zig build -Djs=true          # -> zig-out/js/{uvlparser.wasm,uvlparser.mjs,uvlparser.d.mts}
```

```js
import { UvlParser } from "./uvlparser.mjs";
const loaded = await UvlParser.load(new URL("./uvlparser.wasm", import.meta.url));
if (!loaded.ok) throw new Error(loaded.error.message);
const uvl = loaded.value;

const cnf = uvl.sourceToCnf(uvlSource);   // UVL -> DIMACS
const smt = uvl.sourceToSmt(uvlSource);   // UVL -> SMT-LIB 2
const model = uvl.anyToUvl(text);         // DIMACS / SMT-LIB / FeatureIDE XML / SXFM -> UVL

if (cnf.ok) use(cnf.value.dimacs, cnf.value.nonBoolean, cnf.warnings);
else show(cnf.error.code, cnf.error.message);
```

Neither `load` nor any conversion throws: each returns `{ ok: true, value, warnings }` or `{ ok: false, error: { code, message } }`. `warnings` is a list of `{ code, message }` for what was dropped or changed, the same things the CLIs print on stderr.

`dimacsToUvl`, `smtToUvl`, `featureideToUvl` and `sxfmToUvl` are available individually too. `sourceToCnf` also returns `variables` (the names, index = id - 1) and `clauses`.

### Errors and warnings

Both have a `code` and a `message`. Where they are known they also have `feature`, the name of the feature concerned, and `line`, 1-based in the text you passed in. Summary warnings (such as the number of dropped descriptions) have neither.

`=>` and `<=>` are left-associative, as in the UVL grammar: `A => B => C` is `(A => B) => C`.

### Boolean level only

```js
const loaded = await UvlParser.load(wasmUrl, { booleanOnly: true });
```

Such a parser accepts and returns only models at the Boolean level. Anything above it gives a `not_boolean` error that names the construct: a group or feature cardinality, a `constraint`/`constraints` attribute, or a constraint with a comparison or an attribute reference. So do features of type `Integer`, `Real` or `String`, and imports, as imported models are not loaded. `Boolean` features and value attributes are allowed.

### Model as JSON

To read or edit a model without parsing UVL, `parse(uvlSource)` (or `parseFeatureide(xml)`, `parseSxfm(text)`) returns it as a plain object, and `toUvl(model)` writes it back:

```js
const model = uvl.parse(source).value;
model.root.groups[0].features[0].abstract = true;
const written = uvl.toUvl(model);   // { ok, value: "features\n ...", warnings }
```

```jsonc
{
  "namespace": null, "includes": [], "imports": [],
  "root": {
    "name": "My Shop", "abstract": false, "attributes": [{ "key": "price", "value": "1.50" }],
    "groups": [{ "kind": "optional", "features": [{ "name": "B", "abstract": false, "attributes": [], "groups": [] }] }]
  },
  "constraints": [{ "text": "B => !\"My Shop\"", "ast": { "op": "=>", "args": [{ "feature": "B" }, { "op": "!", "args": [{ "feature": "My Shop" }] }] } }]
}
```

Features also carry `type` and `cardinality` (`{min, max}`, `max: null` for `*`) where declared. Group kinds are `mandatory`, `optional`, `or`, `alternative` and `cardinality` (with `min`, `max`). Names are unquoted; attribute values, `namespace`, `includes` and `imports` are UVL source text. `toUvl` writes constraints from `ast` and ignores `text`, and it fails instead of producing invalid UVL. A feature of an imported model (`import.Feature`) has `reference: ["import", "Feature"]` instead of `name`, and so has a use of it in a constraint. Comments and layout are not kept. `uvlparser.d.mts` has the full types; TypeScript picks them up by itself. The wasm module is built `-Doptimize=small` unless `-Djs-fast=true` is passed alongside `-Doptimize=...`. Only the text-in/text-out pipeline is exposed (no Lark/ANTLR backends).

## Pyodide / WebAssembly

`libuvlparser.so` (the same C ABI the native Python API binds to via ctypes) can also be built for `wasm32-emscripten` and loaded inside [Pyodide](https://pyodide.org/), whose `ctypes.CDLL` is patched to `dlopen` Emscripten side modules. `uvllang/_zig.py` needs no Pyodide-specific code for this - its path search and `ctypes.CDLL(path)` call are format-agnostic. The 4 CLI binaries aren't part of this build  and neither are the other backends `backend="lark"`/`"antlr"` and their supporting Python packages. `setup.py` drops both post-build for a Pyodide wheel specifically, shrinking it to ~90KB compressed.

```bash
cd parser
zig build -Dpyodide=true \
  --sysroot "$(em-config CACHE)/sysroot" \
  -Demcc="$(dirname "$(command -v em-config)")/emcc" \
  -Doptimize=small
```

Requires the emscripten toolchain from pyodide-build's xbuildenv (`em-config`/`emcc` on PATH, `pyodide xbuildenv install-emscripten`). Produces `zig-out/lib/libuvlparser.so`. `setup.py`'s build step runs this automatically when `PYODIDE=1` is set (the signal `pyodide-build` sets in its own build environment), in place of the native build.

The build is two steps (`parser/build.zig`'s `buildPyodideLib`):

1. `b.addLibrary` compiles the module graph to a wasm32-emscripten **static archive** linked against Emscripten libc (`zig build` forwards `--sysroot` to that compile step).
2. `emcc -sSIDE_MODULE=1` links that archive into the final `.so`.

Step 2 is what makes it a real Emscripten side module: `malloc`/`free` resolve to imports from the Pyodide main module, so allocation goes through the host's allocator. A self-contained wasm build instead carries its own allocator and grows the shared `WebAssembly.Memory` with a raw `memory.grow`, which detaches every typed-array view Emscripten and libffi hold and crashes the runtime on the first allocating call (the uvllang 0.4.0 bug).

Also needs one `capi.zig` workaround for a gap in Zig's `wasm32-emscripten` support (gated on `builtin.target.cpu.arch.isWasm()`, native build unaffected, see [ziglang/zig#25856](https://github.com/ziglang/zig/issues/25856)): Zig's default debug-I/O backend (`std.Io.Threaded`, the panic machinery linked into every build) depends on a `getrandom` binding `std/posix.zig` doesn't define for the `.emscripten` OS tag, so it's overridden with `std.Io.failing`. The wasm build also uses `std.heap.c_allocator` (native uses `smp_allocator`, which needs threads).

`tests/test_pyodide_wasm.py` builds the `.so` and loads it inside a **real Pyodide runtime** (`tests/pyodide_e2e.mjs`), through Pyodide's own dynamic linker and ctypes shim, then runs `uvl_source_to_cnf` on real models including one large enough to force heap growth. It also asserts the `.so` imports `malloc`/`free` (the 0.4.0 regression guard).

`libuvlparser.so` is bundled as real `package_data` (`uvllang/_zig_libs/`, populated by `setup.py`'s build hook before packaging), so a wheel built this way is installable and functional on its own - see [Releasing](#releasing) for the full `pyodide build` flow that produces a properly `pyemscripten_*_wasm32`-tagged wheel.

## Dependencies

- `python-sat` - CNF handling
- `lark` - optional (`uvllang[lark]`), `backend="lark"` in the Python API
- `antlr4-python3-runtime` - optional (`uvllang[antlr]`), `backend="antlr"` in the Python API
- `z3-solver` - optional, for solving SMT output and testing uvl2smt

## Testing

```bash
pip install -e .[dev]
pytest tests/
```

The suite needs `zig`, `node`, Chromium/Chrome (JS build in a real browser) and Pyodide's emscripten toolchain (`pyodide xbuildenv install-emscripten`). A missing one fails the run instead of skipping - set `UVL_ALLOW_SKIP=1` to skip those tests on purpose.

## Releasing

`scripts/release.sh` builds everything `twine upload` needs - the sdist, the native wheel, and the Pyodide/wasm32 wheel - into `dist/`, validated with `twine check`. It doesn't upload anything - review `dist/` and run `twine upload dist/*` yourself.

```bash
pip install build twine pyodide-build
pyodide xbuildenv install-emscripten            # pyodide-build's own correctly-pinned Emscripten --
                                                 # do NOT rely on a system/distro emscripten package,
                                                 # it will almost certainly be the wrong version
scripts/release.sh
```

The native wheel is tagged `manylinux2014` directly by `setup.py` - the Zig artifacts are fully statically linked (no libc dependency), so no `auditwheel` repair step or manylinux build container is needed. The Pyodide step prepends the xbuildenv's emscripten dir to `PATH` (`pyodide build` otherwise checks whatever `emcc` PATH resolves to and aborts on a version mismatch). The script aborts before building anything if `pyodide` is missing rather than silently producing a partial `dist/` - pass `--skip-pyodide` to opt out on purpose instead.

## References

### Overview Paper for UVL
```bibtex
@article{UVL2024,
  title   = {UVL: Feature modelling with the Universal Variability Language},
  author  = {David Benavides and Chico Sundermann and Kevin Feichtinger and José A. Galindo and Rick Rabiser and Thomas Thüm},
  journal = {Journal of Systems and Software},
  volume  = {225},
  pages   = {112326},
  year    = 2025,
  doi     = {https://doi.org/10.1016/j.jss.2024.112326},
}
```

### Language Levels in UVL
```bibtex
@inproceedings{SVT+:SPLC23,
	title     = {{UVLParser: Extending UVL With Language Levels and Conversion Strategies}},
	author    = {Sundermann, Chico and Vill, Stefan and Th\"{u}m, Thomas and Feichtinger, Kevin and Agarwal, Prankur and Rabiser, Rick and Galindo, Jos\'{e} A. and Benavides, David},
	booktitle = {Proc.\ Int'l Systems and Software Product Line Conf.\ (SPLC)},
	pages     = {39--42},
	location  = "Tokyo, Japan",
	doi       = {10.1145/3579028.3609013},
	publisher = {ACM},
	address   = {New York, NY, USA},
	month     = aug,
	year      = 2023,
	keywords  = {variability language, feature model, variability model},
}
```
## Links

- [UVL Parser](https://github.com/Universal-Variability-Language/uvl-parser)
- [UVL Models](https://github.com/Universal-Variability-Language/uvl-models)
- [UVL Website](https://universal-variability-language.github.io/)
