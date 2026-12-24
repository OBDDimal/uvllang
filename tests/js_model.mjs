// The model as JSON in the standalone JS build: parse, toUvl, parseFeatureide
// and the CNF variable map.
// Usage: node js_model.mjs <js-dir> <model.uvl>... ; prints one JSON line.
import fs from "fs";
import path from "path";
import { pathToFileURL } from "url";

const [, , jsDir, ...models] = process.argv;
const { UvlParser } = await import(pathToFileURL(path.join(jsDir, "uvlparser.mjs")));
const uvl = (await UvlParser.load(path.join(jsDir, "uvlparser.wasm"))).value;
const value = (r) => { if (!r.ok) throw new Error(r.error.message); return r.value; };

// What the model means, apart from how it is written: the source text of
// constraints, and clauses by name instead of by id (quotes change the order).
const meaning = (m) => JSON.stringify(m, (k, v) => (k === "text" ? undefined : v));
const clauses = (cnf) => cnf.dimacs.split("\n").filter((l) => / 0$/.test(l) && !/^[cp] /.test(l))
  .map((l) => l.split(" ").slice(0, -1).map((x) => (x < 0 ? "-" : "") + cnf.variables[Math.abs(x) - 1]).sort().join(" "))
  .sort().join("\n");
const options = { conversion: true, risky: true };

const failures = [];
for (const file of models) {
  // `{abstract true}` is written back as `{abstract}`.
  const source = fs.readFileSync(file, "utf8").replace(/abstract true/g, "abstract");
  const model = value(uvl.parse(source));
  const written = value(uvl.toUvl(model));
  if (meaning(value(uvl.parse(written))) !== meaning(model)) failures.push([file, "json"]);
  if (clauses(value(uvl.sourceToCnf(source, options))) !== clauses(value(uvl.sourceToCnf(written, options))))
    failures.push([file, "cnf"]);
  // The SMT writer goes by declaration order, so its text must be identical.
  if (value(uvl.sourceToSmt(source, options)) !== value(uvl.sourceToSmt(written, options)))
    failures.push([file, "smt"]);
}

const small = 'features\n    "My R"\n        optional\n            B\n            C\nconstraints\n    B | C & !B\n';
const cnf = value(uvl.sourceToCnf(small));
const model = value(uvl.parse(small));
const edit = (change) => { const m = structuredClone(model); change(m); return uvl.toUvl(m); };
const xml = '<featureModel><struct><and name="R"><feature name="A" mandatory="true"/></and></struct>' +
  '<constraints><rule><var>Q</var></rule></constraints></featureModel>';

console.log(JSON.stringify({
  failures,
  variables: cnf.variables,
  clauses: cnf.clauses,
  model,
  renamed: value(edit((m) => { m.root.groups[0].features[0].name = "D"; m.constraints[0].ast.args[0].feature = "D"; m.constraints[0].ast.args[1].args[1].args[0].feature = "D"; })),
  dangling: edit((m) => { m.root.groups[0].features[0].name = "D"; }),
  badName: edit((m) => { m.root.name = 'a"b'; }),
  imported: (() => {
    const source = "imports\n    sub.model as m\n\nfeatures\n    R\n        optional\n            m.F\n            \"m.F2\"\n\nconstraints\n    m.F.x => \"m.F2\"\n";
    const parsed = value(uvl.parse(source));
    return { parsed, written: value(uvl.toUvl(parsed)) };
  })(),
  badOp: edit((m) => { m.constraints[0].ast = { op: "xor", args: [] }; }),
  badKind: edit((m) => { m.root.groups[0].kind = "some"; }),
  injected: edit((m) => { m.namespace = "a\nfeatures"; }),
  noRoot: uvl.toUvl({}),
  featureide: uvl.parseFeatureide(xml),
}));
