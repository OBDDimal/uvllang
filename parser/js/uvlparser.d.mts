export type Format = "uvl" | "dimacs" | "smt" | "featureide" | "sxfm";

export interface NonBooleanCounts {
  cardinalityGroups: number;
  constraintAttributes: number;
  cardinalityFeatures: number;
  attributeRefConstraints: number;
  comparisonConstraints: number;
  typedFeatures: number;
  attributedFeatures: number;
}

export interface RecoveryOptions {
  optimize?: boolean;
  byName?: boolean;
}

export type WarningCode =
  | "dropped_constraint"
  | "dropped_cardinality"
  | "dropped_attribute"
  | "dropped_metadata"
  | "unsupported_construct"
  | "unsatisfiable_group"
  | "empty_group"
  | "unsatisfiable"
  | "ignored_input";

export type ErrorCode =
  | "load_failed"
  /** Above the Boolean level, with the `booleanOnly` option. */
  | "not_boolean"
  | "lex_error"
  | "parse_error"
  | "unknown_feature"
  | "out_of_memory"
  | "invalid_input"
  | "invalid_option"
  /** A crash inside the module. The parser stays usable. */
  | "internal";

/** Where a warning or an error is. Each field is there only if known. */
export interface Location {
  /** The name of the feature it is about. */
  feature?: string;
  /** 1-based, in the text you passed in. */
  line?: number;
}

export interface Warning extends Location {
  code: WarningCode;
  message: string;
}

/** What `load` and every conversion return; none of them throws. */
export type Result<T> =
  | { ok: true; value: T; warnings: Warning[] }
  | { ok: false; error: Location & { code: ErrorCode; message: string } };

export interface CardinalityRange {
  min: number;
  /** null: no upper bound */
  max: number | null;
}

export type Reference =
  | { feature: string; attribute?: string }
  /** A name that only an imported model declares, split at the dots. */
  | { reference: string[] };

export type Expression =
  | Reference
  /** The literal as written. */
  | { number: string }
  | { string: string }
  | { op: "!" | "len" | "floor" | "ceil"; args: [Expression] }
  /** `&` and `|` take any number of arguments, the others two. */
  | { op: "&" | "|" | "=>" | "<=>" | "==" | "!=" | "<" | "<=" | ">" | ">=" | "+" | "-" | "*" | "/"; args: Expression[] }
  | { op: "sum" | "avg"; attribute: string; scope?: Reference };

export interface Constraint {
  /** The source text. `toUvl` ignores it and writes `ast`. */
  text?: string;
  ast: Expression;
}

export type Attribute =
  /** `value` is UVL source text: `3`, `'x'`, `true`, `[1, 2]`, `{a 1}`. */
  | { key: string; value?: string }
  | { constraint: Constraint }
  | { constraints: Constraint[] };

export type Group = { features: Feature[] } & (
  | { kind: "mandatory" | "optional" | "or" | "alternative" }
  | ({ kind: "cardinality" } & CardinalityRange)
);

/** `reference` instead of `name` for a feature of an imported model. */
export type Feature = ({ name: string } | { reference: string[] }) & {
  type?: "Boolean" | "Integer" | "Real" | "String";
  cardinality?: CardinalityRange;
  abstract?: boolean;
  attributes?: Attribute[];
  groups?: Group[];
};

export interface Model {
  namespace?: string | null;
  includes?: string[];
  imports?: { name: string; alias?: string }[];
  root: Feature;
  constraints?: Constraint[];
}

export interface Cnf {
  dimacs: string;
  /** The variable names, index = id - 1. */
  variables: string[];
  clauses: number;
  nonBoolean: NonBooleanCounts;
}

/** Which input format `text` is, by content (same rules as `any2uvl`). */
export function sniffFormat(text: string): Format;

export class UvlParser {
  static load(
    source: string | URL | Request | Response | BufferSource | WebAssembly.Module,
    options?: { booleanOnly?: boolean },
  ): Promise<Result<UvlParser>>;

  sourceToCnf(
    source: string,
    options?: { simplify?: boolean; noSsr?: boolean; conversion?: boolean; risky?: boolean; maxClauses?: number; maxInstances?: number },
  ): Result<Cnf>;
  /** UVL source -> the whole model. */
  parse(source: string): Result<Model>;
  /** FeatureIDE XML -> the whole model. */
  parseFeatureide(xml: string): Result<Model>;
  /** SXFM (S.P.L.O.T.) -> the whole model. */
  parseSxfm(sxfm: string): Result<Model>;
  /** A model -> UVL source. */
  toUvl(model: Model): Result<string>;
  sourceToSmt(source: string, options?: { risky?: boolean; maxInstances?: number }): Result<string>;
  dimacsToUvl(dimacs: string, options?: RecoveryOptions): Result<string>;
  smtToUvl(smt: string, options?: RecoveryOptions): Result<string>;
  featureideToUvl(xml: string): Result<string>;
  sxfmToUvl(sxfm: string): Result<string>;
  uvlToFeatureide(source: string, options?: { conversion?: boolean; risky?: boolean; maxClauses?: number; maxInstances?: number }): Result<string>;
  uvlToSxfm(source: string, options?: { conversion?: boolean; risky?: boolean; maxClauses?: number; maxInstances?: number }): Result<string>;
  anyToUvl(text: string, options?: RecoveryOptions): Result<string>;
}
