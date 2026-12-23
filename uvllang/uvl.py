from contextlib import nullcontext
import os
import re
import sys
import warnings

from pysat.formula import CNF

from uvllang import _zig


class NonBooleanConstructError(ValueError):
    """Raised by to_cnf() for constructs above the Boolean language level
    (README.md#non-boolean-constructs). drop_non_boolean=True warns instead.
    """


class _ZigBuilder:
    """UVL.builder()'s return value for backend="zig": exposes
    .root_feature/.feature_hierarchy.
    """

    def __init__(self, root_feature, feature_hierarchy):
        self.root_feature = root_feature
        self.feature_hierarchy = feature_hierarchy


_XML_ROOT_RE = re.compile(
    r"\s*(?:<\?.*?\?>\s*|<!--.*?-->\s*|<!(?!--)[^>]*>\s*)*"
    r"<(featureModel|extendedFeatureModel|feature_model)[\s>/]",
    re.DOTALL,
)


def _sniff_format(text):
    """The format of a from_file input, by content: "dimacs" (a `p cnf` or
    `p sat` header), "smt" (the first line that is not a comment opens with
    `(`), "featureide" or "sxfm" (XML with the document element
    `featureModel`/`extendedFeatureModel` or `feature_model`), else "uvl".
    Comment lines (`c ` in DIMACS, `;` in SMT-LIB) are skipped.
    """
    if text.lstrip().startswith("<"):
        m = _XML_ROOT_RE.match(text)
        if m:
            return "sxfm" if m.group(1) == "feature_model" else "featureide"
    for line in text.splitlines():
        s = line.strip()
        if not s:
            continue
        if s.startswith("p cnf") or s.startswith("p sat"):
            return "dimacs"
        if s[0] == "c" and (len(s) == 1 or s[1] == " "):
            continue
        if s[0] == ";":
            continue
        if s[0] == "(":
            return "smt"
        return "uvl"
    return "uvl"


def _backend_module(name):
    """Imports the Lark or ANTLR parser module on first use, so that
    neither optional dependency is needed by the default backend.
    """
    if name == "antlr":
        from uvllang.antlr4 import uvl_antlr_parser

        return uvl_antlr_parser
    from uvllang.lark import uvl_lark_parser

    return uvl_lark_parser


# `{key [` or `, key [`; `constraints [...]` is a different construct.
_VECTOR_ATTRIBUTE = re.compile(r'[{,]\s*(?!constraints\b)("[^"\n]*"|\w+)\s+\[')
# `{key {` or `, key {`
_NESTED_ATTRIBUTE = re.compile(r'[{,]\s*("[^"\n]*"|\w+)\s+\{')
_IMPORTS = re.compile(r"^imports\b", re.MULTILINE)

# Sources whose warnings were already shown, so that the same model is not
# reported again each time it is loaded.
_reported = set()


class UVL:
    """
    backend: "zig" (default), "lark", or "antlr".

    "zig" runs the whole pipeline natively. `.tree` returns each backend's
    own shape: a Lark Tree, an ANTLR ParserRuleContext, or for "zig" the
    dict from uvllang._zig.parse_source_full.

    Exactly one of from_file, from_str, or from_cnf must be given:

      - from_file: a path to a .uvl, DIMACS (.dimacs/.cnf), SMT-LIB 2
        (.smt2), FeatureIDE XML, or SXFM (S.P.L.O.T.) file. The format is
        detected from the content, not the extension. DIMACS/SMT inputs
        are run through any2uvl recovery first; FeatureIDE XML/SXFM
        already carry their hierarchy and are converted directly. The
        resulting UVL text is then parsed like from_str.
      - from_str: UVL source text.
      - from_cnf: a pysat.formula.CNF-like object (anything with a
        .to_dimacs() method). To recover from a DIMACS *file*, use
        from_file.

    optimize/by_name are any2uvl recovery-quality knobs (see
    uvllang._zig.dimacs_to_uvl); they only apply when the input is
    recovered (from_cnf, or a DIMACS/SMT from_file).

    to_uvl()/to_file() emit the model as UVL text: the source as given, or
    the recovery output for a model built from CNF/SMT.

    to_cnf()/to_dimacs() support only the Boolean language level
    (README.md#non-boolean-constructs) and raise NonBooleanConstructError if
    the model has group cardinality, feature-local constraint attributes,
    or a feature cardinality above 1; drop_non_boolean=True warns instead.
    to_smt() has no such restriction.

    risky=True allows the conversions that can blow up (README.md#risky);
    max_clauses (default 100000, per group or constraint) and max_instances
    (default 10000 features) raise their limits, and need risky=True.

    conversion=True converts group cardinality and feature-local
    constraints instead of dropping them (Sundermann et al., SPLC'23) and
    expands feature cardinality, on every backend.

    simplify=True runs the subsumption elimination and self-subsuming
    resolution pass (README.md#cnf-clause-set-simplification). With
    no_ssr=True it keeps only the subsumption elimination.
    """

    def __init__(
        self,
        from_file=None,
        from_str=None,
        from_cnf=None,
        backend="zig",
        drop_non_boolean=False,
        simplify=False,
        no_ssr=False,
        conversion=False,
        risky=False,
        max_clauses=None,
        max_instances=None,
        optimize=False,
        by_name=False,
    ):
        sources = [s for s in (from_file, from_str, from_cnf) if s is not None]
        if len(sources) != 1:
            raise ValueError(
                "Exactly one of from_file, from_str, or from_cnf is required"
            )

        recovered = False  # built from CNF/SMT via any2uvl?

        if from_cnf is not None:
            if isinstance(from_cnf, (str, os.PathLike)):
                raise TypeError(
                    "from_cnf takes a pysat.formula.CNF-like object (anything "
                    "with a .to_dimacs() method); to recover from a DIMACS "
                    "file, pass it as from_file"
                )
            from_str = _zig.dimacs_to_uvl(
                from_cnf.to_dimacs().encode("utf-8"),
                optimize=optimize,
                by_name=by_name,
            )
            recovered = True
        elif from_file is not None:
            with open(from_file, "r", encoding="utf-8-sig") as f:
                text = f.read()
            fmt = _sniff_format(text)
            if fmt == "dimacs":
                from_str = _zig.dimacs_to_uvl(
                    text.encode("utf-8"), optimize=optimize, by_name=by_name
                )
                from_file, recovered = None, True
            elif fmt == "smt":
                from_str = _zig.smt_to_uvl(
                    text.encode("utf-8"), optimize=optimize, by_name=by_name
                )
                from_file, recovered = None, True
            elif fmt in ("featureide", "sxfm"):
                convert = (
                    _zig.featureide_to_uvl if fmt == "featureide" else _zig.sxfm_to_uvl
                )
                from_str, from_file = convert(text.encode("utf-8")), None

        if not recovered and (optimize or by_name):
            raise ValueError(
                "optimize/by_name only apply to recovered input (from_cnf, "
                "or a DIMACS/SMT file via from_file); FeatureIDE XML/SXFM "
                "input is converted directly"
            )

        if backend not in ("zig", "lark", "antlr"):
            raise ValueError(
                f"backend must be one of 'zig', 'lark', 'antlr', got {backend!r}"
            )

        self._parser_module = None
        if backend in ("antlr", "lark"):
            # Fail fast before parsing.
            self._parser_module = _backend_module(backend)
            self._parser_module.load()

        self._backend = backend
        self._drop_non_boolean = drop_non_boolean
        self._simplify = simplify
        self._no_ssr = no_ssr
        self._conversion = conversion
        self._risky = risky
        if (max_clauses or max_instances) and not risky:
            raise ValueError(
                "max_clauses and max_instances change the limits of risky "
                "conversions and need risky=True"
            )
        self._limits = (max_clauses or 0, max_instances or 0)
        self._file_path = from_file
        self._content = from_str
        self._tree = None
        self._extractor = None
        self._builder = None
        self._zig_dimacs = None
        self._non_boolean = None
        self._source = None
        self._zig_full = None
        self._parse()

    def _ensure_zig_full(self):
        """Runs `parse_source_full` on first use."""
        if self._zig_full is None:
            with _zig.quiet_parse_warnings():
                self._zig_full = _zig.parse_source_full(self._source)
        return self._zig_full

    def _read_content(self):
        if self._file_path:
            with open(self._file_path, "r", encoding="utf-8-sig") as f:
                return f.read()
        return self._content

    def _check_non_boolean(self):
        """Raises NonBooleanConstructError unless drop_non_boolean is set.
        `is_non_boolean_threatening` decides which counts matter.
        """
        if self._drop_non_boolean:
            return
        if _zig.is_non_boolean_threatening(self._non_boolean, self._conversion):
            found = ", ".join(f"{c}={n}" for c, n in self._non_boolean.items() if n)
            raise NonBooleanConstructError(
                f"model uses constructs above the Boolean language level "
                f"that would be silently dropped: {found}. Pass "
                "drop_non_boolean=True to warn and continue instead."
            )

    def _warn_unsupported(self):
        """Warns about imports and vector/nested attributes. The zig parser
        does it itself on stderr, the other backends and the wasm build
        cannot.
        """
        if self._backend == "zig" and sys.platform != "emscripten":
            return
        if not self._first_report:
            return
        if _IMPORTS.search(self._source):
            warnings.warn(
                "imports and namespaces are not supported: imported models are "
                "not loaded, so their features have no subtree and their "
                "constraints are missing",
                stacklevel=4,
            )
        for found in _VECTOR_ATTRIBUTE.finditer(self._source):
            warnings.warn(
                f"vector attributes are not supported: '{found.group(1)}' is dropped, "
                "a constraint naming it is an error",
                stacklevel=4,
            )
        for found in _NESTED_ATTRIBUTE.finditer(self._source):
            warnings.warn(
                f"nested attributes are not supported: '{found.group(1)}' is kept as "
                "written but left out of SMT-LIB and CNF, and a constraint naming "
                "it is an error",
                stacklevel=4,
            )

    def _convert_with_zig(self):
        # Other backends warn in Python, see `_warn_unsupported`.
        quiet = self._backend != "zig" or not self._first_report
        with _zig.quiet_parse_warnings() if quiet else nullcontext():
            self._non_boolean, self._zig_dimacs = _zig.parse_source_to_cnf(
                self._source,
                simplify=self._simplify,
                no_ssr=self._no_ssr,
                conversion=self._conversion,
                risky=self._risky,
                limits=self._limits,
            )

    def _parse(self):
        self._source = self._read_content()
        self._first_report = hash(self._source) not in _reported
        _reported.add(hash(self._source))
        self._warn_unsupported()

        if self._backend == "zig":
            self._convert_with_zig()
            return

        self._tree, self._extractor, self._builder = self._parser_module.parse(
            self._source
        )

        # Only the zig parser converts and expands feature cardinality.
        if self._conversion or self._extractor.cardinality_feature_count:
            self._convert_with_zig()
            return

        # The zig parser also rejects unknown references, as for its own backend.
        if not _IMPORTS.search(self._source):
            with _zig.quiet_parse_warnings():
                _zig.parse_source_full(self._source)

        features = sorted(set(self._extractor.features))
        root = self._builder.root_feature or None
        self._non_boolean, self._zig_dimacs = _zig.hierarchy_to_cnf(
            features,
            root,
            self._builder.feature_hierarchy,
            # Both kinds: hierarchy_to_cnf decides Boolean or not itself.
            self.constraints,
            simplify=self._simplify,
            no_ssr=self._no_ssr,
            cardinality_groups=self._builder.cardinality_groups,
        )
        self._non_boolean.update(
            cardinality_groups=self._builder.cardinality_group_count,
            constraint_attributes=self._extractor.constraint_attribute_count,
            cardinality_features=self._extractor.cardinality_feature_count,
            typed_features=len(self._extractor.feature_types),
            attributed_features=len(self._extractor.feature_attributes),
        )

    @property
    def tree(self):
        """The backend's parse tree: a Lark Tree, an ANTLR ParserRuleContext,
        or for "zig" the flat dict of `parse_source_full` (the zig AST does
        not cross the C ABI).
        """
        if self._backend == "zig":
            return self._ensure_zig_full()
        return self._tree

    @property
    def features(self):
        """All feature names, in document order, as written in the model.
        With feature cardinality above 1 and `conversion`/`risky`, the CNF and
        SMT-LIB output also contain the clones (`F@1`, `F@2`, ...) and helper
        features, which are not listed here: a model can have very many."""
        if self._backend == "zig":
            return self._ensure_zig_full()["features"]
        return self._extractor.features

    @property
    def num_features(self):
        """Number of features in the model."""
        return len(self.features)

    @property
    def constraints(self):
        return self.boolean_constraints + self.arithmetic_constraints

    @property
    def num_constraints(self):
        """Number of constraints (boolean + arithmetic)."""
        return len(self.constraints)

    @property
    def boolean_constraints(self):
        """Boolean constraints convertible to CNF."""
        if self._backend == "zig":
            return self._ensure_zig_full()["boolean_constraints"]
        return self._extractor.boolean_constraints

    @property
    def arithmetic_constraints(self):
        """Arithmetic constraints not convertible to CNF."""
        if self._backend == "zig":
            return self._ensure_zig_full()["arithmetic_constraints"]
        return self._extractor.arithmetic_constraints

    @property
    def feature_types(self):
        """Feature type annotations."""
        if self._backend == "zig":
            return self._ensure_zig_full()["feature_types"]
        return self._extractor.feature_types

    @property
    def feature_attributes(self):
        """Feature attributes with their values."""
        if self._backend == "zig":
            return self._ensure_zig_full()["feature_attributes"]
        return self._extractor.feature_attributes

    def builder(self):
        """Feature hierarchy builder."""
        if self._backend == "zig":
            full = self._ensure_zig_full()
            return _ZigBuilder(full["root"], full["feature_hierarchy"])
        return self._builder

    @property
    def feature_tree(self):
        """The feature hierarchy as a nested dict, rooted at the model's
        root feature:

            {"name": ..., "mandatory": [...], "optional": [...],
             "groups": [{"type": "or"/"xor"/..., "members": [...]}, ...]}

        Each entry of "mandatory", "optional" and "members" has the same
        shape. None if the model has no root feature.

        It is built from the "groups" of `builder().feature_hierarchy`, which
        also lists plain children as "mandatory_children" and
        "optional_children" groups. Those become the "mandatory" and
        "optional" lists, the other group kinds stay under "groups".
        """
        b = self.builder()
        root = b.root_feature
        if not root:
            return None
        flat = b.feature_hierarchy

        def build(name):
            info = flat.get(name, {"groups": []})
            mandatory, optional, groups = [], [], []
            for kind, members in info["groups"]:
                if kind == "mandatory_children":
                    mandatory.extend(build(m) for m in members)
                elif kind == "optional_children":
                    optional.extend(build(m) for m in members)
                else:
                    groups.append(
                        {"type": kind, "members": [build(m) for m in members]}
                    )
            return {
                "name": name,
                "mandatory": mandatory,
                "optional": optional,
                "groups": groups,
            }

        return build(root)

    def to_cnf(self):
        """The CNF as a `pysat.formula.CNF`. Variable ids follow the
        alphabetical order of the feature names. Raises
        NonBooleanConstructError unless drop_non_boolean was set.
        """
        self._check_non_boolean()
        return CNF(from_string=self._zig_dimacs.decode("utf-8"))

    def to_dimacs(self, filepath):
        """Writes the DIMACS output of `uvl2cnf` to `filepath`."""
        self._check_non_boolean()
        _zig.write_bytes(self._zig_dimacs, filepath)

    def to_smt(self, filepath=None):
        """The model as SMT-LIB 2, for all backends. Returns the text, or
        writes it to `filepath` and returns None.
        """
        with _zig.quiet_parse_warnings():
            return _zig.source_to_smt(self._source, filepath, self._risky, self._limits)

    def _write_or_return(self, text, filepath):
        if filepath is None:
            return text
        with open(filepath, "w", encoding="utf-8") as f:
            f.write(text)

    def to_featureide(self, filepath=None, conversion=False, risky=False):
        """The model as FeatureIDE XML (like `uvl2old`), for all backends.
        Only the Boolean level is written: typed features, non-scalar
        attributes and non-Boolean constraints are dropped, and scalar
        attributes become `<property>` elements. Group cardinalities have no
        FeatureIDE form and are dropped with a warning, unless
        `conversion=True` (here or in the constructor) encodes them, and
        feature-local constraints, as constraints. Feature cardinality above 1 is written as clones with
        `conversion=True` and `risky=True` and dropped with a warning
        otherwise. A group mixed with other children, or several groups
        on one feature, raises ValueError. Returns the text, or writes it
        to `filepath` and returns None.
        """
        with _zig.quiet_parse_warnings():
            text = _zig.uvl_to_featureide(
                self._source,
                conversion or self._conversion,
                risky or self._risky,
                self._limits,
            )
        return self._write_or_return(text, filepath)

    def to_sxfm(self, filepath=None, conversion=False, risky=False):
        """The model as SXFM (S.P.L.O.T.), see `to_featureide`. Group
        cardinalities are kept as `:g [min,max]`.
        """
        with _zig.quiet_parse_warnings():
            text = _zig.uvl_to_sxfm(
                self._source,
                conversion or self._conversion,
                risky or self._risky,
                self._limits,
            )
        return self._write_or_return(text, filepath)

    def to_uvl(self):
        """The model as UVL text, as given or as recovered from CNF/SMT."""
        return self._source

    def to_file(self, filepath):
        """Write to_uvl() to `filepath`."""
        with open(filepath, "w", encoding="utf-8") as f:
            f.write(self._source)
