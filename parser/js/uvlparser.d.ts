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

/** Which input format `text` is, by content (same rules as `any2uvl`). */
export function sniffFormat(text: string): Format;

export class UvlParser {
  static load(
    source: string | URL | Request | Response | BufferSource | WebAssembly.Module,
  ): Promise<UvlParser>;

  sourceToCnf(
    source: string,
    options?: { simplify?: boolean; noSsr?: boolean; conversion?: boolean; risky?: boolean; maxClauses?: number; maxInstances?: number },
  ): { dimacs: string; nonBoolean: NonBooleanCounts };
  sourceToSmt(source: string, options?: { risky?: boolean; maxInstances?: number }): string;
  dimacsToUvl(dimacs: string, options?: RecoveryOptions): string;
  smtToUvl(smt: string, options?: RecoveryOptions): string;
  featureideToUvl(xml: string): string;
  sxfmToUvl(sxfm: string): string;
  uvlToFeatureide(source: string, options?: { conversion?: boolean; risky?: boolean; maxClauses?: number; maxInstances?: number }): string;
  uvlToSxfm(source: string, options?: { conversion?: boolean; risky?: boolean; maxClauses?: number; maxInstances?: number }): string;
  anyToUvl(text: string, options?: RecoveryOptions): string;
}
