"""ctypes bindings for the Zig library (parser/src/capi.zig).

  - `parse_source_to_cnf`: UVL source to DIMACS.
  - `parse_source_full`: the features, types, hierarchy, attributes and
    constraint texts of a model, without CNF.
  - `hierarchy_to_cnf`: CNF generation for a hierarchy and constraints that
    Python (ANTLR or Lark) already extracted.
  - `is_non_boolean_threatening`: whether `UVL(drop_non_boolean=False)` should
    raise for a `non_boolean` dict.
  - `dimacs_to_uvl`, `smt_to_uvl`, `featureide_to_uvl`, `sxfm_to_uvl`: the
    `any2uvl` conversions.
  - `source_to_smt`, `uvl_to_featureide`, `uvl_to_sxfm`: the other writers.

`hierarchy_to_cnf` and `parse_source_to_cnf` return `(non_boolean, raw_dimacs)`
where `raw_dimacs` is the DIMACS text as the library wrote it.
"""

import contextlib
import ctypes
import os

_ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
_LIB_NAMES = ("libuvlparser.so", "libuvlparser.dylib", "uvlparser.dll")
# Searched in order. A development checkout has parser/zig-out/lib, and it
# must win over the bundled copy, which running setup.py's build hook in the
# checkout leaves behind (possibly built for wasm). An installed package has
# no parser/ directory and falls through to the copy that setup.py bundled.
_LIB_DIRS = (
    os.path.join(_ROOT, "parser", "zig-out", "lib"),
    os.path.join(os.path.dirname(os.path.abspath(__file__)), "_zig_libs"),
)

_NO_ROOT = ctypes.c_size_t(-1).value


class _CEdge(ctypes.Structure):
    _fields_ = [
        ("parent_idx", ctypes.c_size_t),
        ("child_idx", ctypes.c_size_t),
        ("mandatory", ctypes.c_uint8),
    ]


class _CGroup(ctypes.Structure):
    _fields_ = [
        ("parent_idx", ctypes.c_size_t),
        ("kind", ctypes.c_uint8),
        ("member_start", ctypes.c_size_t),
        ("member_count", ctypes.c_size_t),
    ]


_NO_MAX = 0xFFFFFFFF  # capi.zig's `no_max` sentinel for `[min..*]`


class _CCardinalityGroup(ctypes.Structure):
    _fields_ = [
        ("parent_idx", ctypes.c_size_t),
        ("min", ctypes.c_uint32),
        ("max", ctypes.c_uint32),
        ("member_start", ctypes.c_size_t),
        ("member_count", ctypes.c_size_t),
    ]


class _CNonBooleanCounts(ctypes.Structure):
    """Mirrors `NonBooleanCounts` of pipeline.zig, field for field. Tier 1
    first, then tier 2 and 3 (README.md#non-boolean-constructs).
    """

    _fields_ = [
        ("cardinality_groups", ctypes.c_size_t),
        ("constraint_attributes", ctypes.c_size_t),
        ("cardinality_features", ctypes.c_size_t),
        ("attribute_ref_constraints", ctypes.c_size_t),
        ("comparison_constraints", ctypes.c_size_t),
        ("typed_features", ctypes.c_size_t),
        ("attributed_features", ctypes.c_size_t),
    ]

    def as_dict(self):
        return {name: getattr(self, name) for name, _ in self._fields_}


def _load_lib():
    for lib_dir in _LIB_DIRS:
        for name in _LIB_NAMES:
            path = os.path.join(lib_dir, name)
            if os.path.exists(path):
                lib = ctypes.CDLL(path)
                break
        else:
            continue
        break
    else:
        raise RuntimeError(
            "Zig backend not built, run `zig build` in parser/ "
            f"(expected one of {_LIB_NAMES} in one of {_LIB_DIRS})"
        )

    lib.uvl_last_error.restype = ctypes.c_char_p
    lib.uvl_last_error.argtypes = []

    lib.uvl_free_buffer.restype = None
    lib.uvl_free_buffer.argtypes = [ctypes.c_void_p, ctypes.c_size_t]

    lib.uvl_source_to_cnf.restype = ctypes.c_int32
    lib.uvl_source_to_cnf.argtypes = [
        ctypes.c_char_p,
        ctypes.c_size_t,
        ctypes.c_uint8,
        ctypes.c_uint8,
        ctypes.c_uint8,
        ctypes.POINTER(ctypes.c_void_p),
        ctypes.POINTER(ctypes.c_size_t),
        ctypes.POINTER(_CNonBooleanCounts),
    ]

    lib.uvl_hierarchy_to_cnf.restype = ctypes.c_int32
    lib.uvl_hierarchy_to_cnf.argtypes = [
        ctypes.POINTER(ctypes.c_char_p),
        ctypes.c_size_t,
        ctypes.c_size_t,
        ctypes.POINTER(_CEdge),
        ctypes.c_size_t,
        ctypes.POINTER(_CGroup),
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_size_t),
        ctypes.c_size_t,
        ctypes.POINTER(_CCardinalityGroup),
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_size_t),
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_char_p),
        ctypes.c_size_t,
        ctypes.c_uint8,
        ctypes.c_uint8,
        ctypes.c_uint8,
        ctypes.POINTER(ctypes.c_void_p),
        ctypes.POINTER(ctypes.c_size_t),
        ctypes.POINTER(_CNonBooleanCounts),
    ]

    lib.uvl_parse_source_full.restype = ctypes.c_int32
    lib.uvl_parse_source_full.argtypes = [
        ctypes.c_char_p,
        ctypes.c_size_t,
        ctypes.POINTER(ctypes.c_void_p),
        ctypes.POINTER(ctypes.c_size_t),
    ]

    lib.uvl_set_parse_warnings.restype = None
    lib.uvl_set_parse_warnings.argtypes = [ctypes.c_uint8]

    lib.uvl_set_limits.restype = None
    lib.uvl_set_limits.argtypes = [ctypes.c_uint32, ctypes.c_uint32]

    lib.uvl_source_to_smt.restype = ctypes.c_int32
    lib.uvl_source_to_smt.argtypes = [
        ctypes.c_char_p,
        ctypes.c_size_t,
        ctypes.c_uint8,
        ctypes.POINTER(ctypes.c_void_p),
        ctypes.POINTER(ctypes.c_size_t),
    ]

    lib.uvl_is_non_boolean_threatening.restype = ctypes.c_uint8
    lib.uvl_is_non_boolean_threatening.argtypes = [
        ctypes.POINTER(_CNonBooleanCounts),
        ctypes.c_uint8,
    ]

    for name in ("uvl_dimacs_to_uvl", "uvl_smt_to_uvl"):
        fn = getattr(lib, name)
        fn.restype = ctypes.c_int32
        fn.argtypes = [
            ctypes.c_char_p,
            ctypes.c_size_t,
            ctypes.c_uint8,
            ctypes.c_uint8,
            ctypes.POINTER(ctypes.c_void_p),
            ctypes.POINTER(ctypes.c_size_t),
        ]

    for name in (
        "uvl_featureide_to_uvl",
        "uvl_sxfm_to_uvl",
        "uvl_quote_keywords",
    ):
        fn = getattr(lib, name)
        fn.restype = ctypes.c_int32
        fn.argtypes = [
            ctypes.c_char_p,
            ctypes.c_size_t,
            ctypes.POINTER(ctypes.c_void_p),
            ctypes.POINTER(ctypes.c_size_t),
        ]
    for name in ("uvl_uvl_to_featureide", "uvl_uvl_to_sxfm"):
        fn = getattr(lib, name)
        fn.restype = ctypes.c_int32
        fn.argtypes = [
            ctypes.c_char_p,
            ctypes.c_size_t,
            ctypes.c_uint8,
            ctypes.POINTER(ctypes.c_void_p),
            ctypes.POINTER(ctypes.c_size_t),
        ]

    return lib


_lib = None


def _get_lib():
    global _lib
    if _lib is None:
        _lib = _load_lib()
    return _lib


def _check(lib, rc):
    if rc != 0:
        raise ValueError(lib.uvl_last_error().decode("utf-8"))


def _take_buffer(lib, out_ptr, out_len):
    try:
        return ctypes.string_at(out_ptr, out_len.value)
    finally:
        lib.uvl_free_buffer(out_ptr, out_len)


@contextlib.contextmanager
def quiet_parse_warnings():
    """Silences the warnings about the model itself (vector attributes,
    imports, ...) that the library prints on stderr while parsing. The first
    parse of a source reports them, later ones need not.
    """
    lib = _get_lib()
    lib.uvl_set_parse_warnings(0)
    try:
        yield
    finally:
        lib.uvl_set_parse_warnings(1)


def _set_limits(lib, limits):
    """`limits` is (max_clauses, max_instances), 0 for the default. Zig keeps
    them per thread, so they are set right before each call."""
    lib.uvl_set_limits(limits[0], limits[1])


def parse_source_to_cnf(
    source: str,
    simplify: bool = False,
    no_ssr: bool = False,
    conversion: bool = False,
    risky: bool = False,
    limits=(0, 0),
):
    """UVL source text to `(non_boolean, raw_dimacs)`.

    `raw_dimacs` is the DIMACS text as the library wrote it. `non_boolean`
    holds the counts of constructs above the Boolean level
    (README.md#non-boolean-constructs), which the library already warned about
    on stderr. The caller decides whether to raise.

    `simplify` and `no_ssr` are `uvl2cnf --simplify` and `--no-ssr`,
    `conversion` is `--conversion` and `risky` is `--risky`, all off by
    default. `limits` as in `_set_limits`.
    """
    lib = _get_lib()
    src_bytes = source.encode("utf-8")
    out_ptr = ctypes.c_void_p()
    out_len = ctypes.c_size_t()
    non_boolean = _CNonBooleanCounts()
    _set_limits(lib, limits)
    rc = lib.uvl_source_to_cnf(
        src_bytes,
        len(src_bytes),
        1 if simplify else 0,
        1 if no_ssr else 0,
        (1 if conversion else 0) | (2 if risky else 0),
        ctypes.byref(out_ptr),
        ctypes.byref(out_len),
        ctypes.byref(non_boolean),
    )
    _check(lib, rc)
    raw_dimacs = _take_buffer(lib, out_ptr, out_len)
    return non_boolean.as_dict(), raw_dimacs


def is_non_boolean_threatening(non_boolean: dict, conversion: bool = False) -> bool:
    """Whether `non_boolean` should make to_cnf() and to_dimacs() raise. The
    decision is `NonBooleanCounts.isThreatening` in pipeline.zig, as for
    `uvl2cnf --loud`.
    """
    lib = _get_lib()
    counts = _CNonBooleanCounts(**non_boolean)
    return bool(
        lib.uvl_is_non_boolean_threatening(ctypes.byref(counts), 1 if conversion else 0)
    )


_NO_INDEX = 0xFFFFFFFF
_GROUP_KIND_NAMES = ("or", "xor", "mandatory_children", "optional_children")


def _read_u32(data, pos):
    return int.from_bytes(data[pos : pos + 4], "little"), pos + 4


def _read_bytes(data, pos):
    n, pos = _read_u32(data, pos)
    return data[pos : pos + n], pos + n


def _decode_parse_source_full(data: bytes) -> dict:
    pos = 0
    n_features, pos = _read_u32(data, pos)
    features = []
    feature_types = {}
    for _ in range(n_features):
        name_b, pos = _read_bytes(data, pos)
        type_b, pos = _read_bytes(data, pos)
        name = name_b.decode("utf-8")
        features.append(name)
        if type_b:
            feature_types[name] = type_b.decode("utf-8")

    root_idx, pos = _read_u32(data, pos)
    root = features[root_idx] if root_idx != _NO_INDEX else None

    feature_hierarchy = {
        name: {"parent": None, "children": [], "groups": []} for name in features
    }

    n_edges, pos = _read_u32(data, pos)
    for _ in range(n_edges):
        parent_idx, pos = _read_u32(data, pos)
        child_idx, pos = _read_u32(data, pos)
        mandatory = data[pos]
        pos += 1
        parent, child = features[parent_idx], features[child_idx]
        feature_hierarchy[parent]["children"].append(
            (child, "mandatory" if mandatory else "optional")
        )
        feature_hierarchy[child]["parent"] = parent

    n_groups, pos = _read_u32(data, pos)
    for _ in range(n_groups):
        parent_idx, pos = _read_u32(data, pos)
        kind = data[pos]
        pos += 1
        member_count, pos = _read_u32(data, pos)
        members = []
        for _ in range(member_count):
            member_idx, pos = _read_u32(data, pos)
            members.append(features[member_idx])
        feature_hierarchy[features[parent_idx]]["groups"].append(
            (_GROUP_KIND_NAMES[kind], members)
        )

    feature_attributes = {}
    n_attrs, pos = _read_u32(data, pos)
    for _ in range(n_attrs):
        feature_idx, pos = _read_u32(data, pos)
        key_b, pos = _read_bytes(data, pos)
        value_b, pos = _read_bytes(data, pos)
        feature_attributes.setdefault(features[feature_idx], {})[
            key_b.decode("utf-8")
        ] = value_b.decode("utf-8")

    boolean_constraints = []
    arithmetic_constraints = []
    n_constraints, pos = _read_u32(data, pos)
    for _ in range(n_constraints):
        text_b, pos = _read_bytes(data, pos)
        is_boolean = data[pos]
        pos += 1
        text = text_b.decode("utf-8")
        (boolean_constraints if is_boolean else arithmetic_constraints).append(text)

    return {
        "features": features,
        "root": root,
        "feature_types": feature_types,
        "feature_hierarchy": feature_hierarchy,
        "feature_attributes": feature_attributes,
        "boolean_constraints": boolean_constraints,
        "arithmetic_constraints": arithmetic_constraints,
    }


def parse_source_full(source: str) -> dict:
    """Parses UVL source into a dict, without producing CNF:

    {"features": [...],                   # document order
     "root": name-or-None,
     "feature_types": {name: type_str},
     "feature_hierarchy": {name: {"parent": name-or-None,
                                   "children": [(child, "mandatory"/"optional"), ...],
                                   "groups": [(kind_str, [members]), ...]}},
     "feature_attributes": {name: {key: value_str}},  # bare keys are omitted
     "boolean_constraints": [text, ...],
     "arithmetic_constraints": [text, ...]}  # not Boolean-encodable
    """
    lib = _get_lib()
    src_bytes = source.encode("utf-8")
    out_ptr = ctypes.c_void_p()
    out_len = ctypes.c_size_t()
    rc = lib.uvl_parse_source_full(
        src_bytes, len(src_bytes), ctypes.byref(out_ptr), ctypes.byref(out_len)
    )
    _check(lib, rc)
    return _decode_parse_source_full(_take_buffer(lib, out_ptr, out_len))


def write_bytes(data: bytes, filepath) -> None:
    with open(filepath, "wb") as f:
        f.write(data)


def source_to_smt(source: str, filepath=None, risky: bool = False, limits=(0, 0)):
    """UVL source text to SMT-LIB 2. Returns the text, or writes it to
    `filepath` and returns None. `limits` as in `_set_limits`.
    """
    lib = _get_lib()
    src_bytes = source.encode("utf-8")
    out_ptr = ctypes.c_void_p()
    out_len = ctypes.c_size_t()
    _set_limits(lib, limits)
    rc = lib.uvl_source_to_smt(
        src_bytes,
        len(src_bytes),
        1 if risky else 0,
        ctypes.byref(out_ptr),
        ctypes.byref(out_len),
    )
    _check(lib, rc)
    raw = _take_buffer(lib, out_ptr, out_len)
    if filepath is None:
        return raw.decode("utf-8")
    write_bytes(raw, filepath)
    return None


def hierarchy_to_cnf(
    features,
    root,
    feature_hierarchy,
    constraints,
    simplify: bool = False,
    no_ssr: bool = False,
    conversion: bool = False,
    cardinality_groups=None,
    risky: bool = False,
):
    """CNF generation for a model that Python already parsed. Returns
    `(non_boolean, raw_dimacs)` like `parse_source_to_cnf`.

    features: every feature name, quotes included where written.
    root: the root feature name or None.
    feature_hierarchy: {parent: {"children": [(child, "mandatory"/"optional")],
        "groups": [("or"/"xor"/..., [member, ...])]}}.
    constraints: the constraint texts. Each is parsed again here, so the
        `attribute_ref_constraints` and `comparison_constraints` counts are
        exact. The other counts are 0 and are merged in by the caller.
    conversion: encodes `cardinality_groups`, which needs `risky`. A caller adds feature-local
        constraint texts to `constraints`.
    cardinality_groups: [(parent, min, max_or_None, [member, ...])], used only
        with `conversion`.
    """
    lib = _get_lib()

    edges = []
    groups = []
    for parent, info in feature_hierarchy.items():
        for child, child_type in info["children"]:
            edges.append((parent, child, child_type == "mandatory"))
        for group_type, group_members in info["groups"]:
            if group_type in ("or", "xor"):
                groups.append((parent, group_type, group_members))

    index = {name: i for i, name in enumerate(features)}
    feat_bytes = [name.encode("utf-8") for name in features]
    feat_arr = (ctypes.c_char_p * len(feat_bytes))(*feat_bytes)

    c_edges = (_CEdge * len(edges))(
        *[
            _CEdge(index[parent], index[child], 1 if mandatory else 0)
            for parent, child, mandatory in edges
        ]
    )

    member_indices = []
    c_groups = []
    for parent, kind, members in groups:
        start = len(member_indices)
        member_indices.extend(index[m] for m in members)
        c_groups.append(
            _CGroup(index[parent], 0 if kind == "or" else 1, start, len(members))
        )
    c_groups_arr = (_CGroup * len(c_groups))(*c_groups)
    c_members_arr = (ctypes.c_size_t * len(member_indices))(*member_indices)

    cg_member_indices = []
    c_cardinality_groups = []
    for parent, min_, max_, members in cardinality_groups or []:
        start = len(cg_member_indices)
        cg_member_indices.extend(index[m] for m in members)
        c_cardinality_groups.append(
            _CCardinalityGroup(
                index[parent],
                min_,
                _NO_MAX if max_ is None else max_,
                start,
                len(members),
            )
        )
    c_cardinality_groups_arr = (_CCardinalityGroup * len(c_cardinality_groups))(
        *c_cardinality_groups
    )
    c_cg_members_arr = (ctypes.c_size_t * len(cg_member_indices))(*cg_member_indices)

    cons_bytes = [c.encode("utf-8") for c in constraints]
    cons_arr = (ctypes.c_char_p * len(cons_bytes))(*cons_bytes)

    root_index = index[root] if root is not None else _NO_ROOT

    out_ptr = ctypes.c_void_p()
    out_len = ctypes.c_size_t()
    non_boolean = _CNonBooleanCounts()
    rc = lib.uvl_hierarchy_to_cnf(
        feat_arr,
        len(feat_bytes),
        root_index,
        c_edges,
        len(c_edges),
        c_groups_arr,
        len(c_groups_arr),
        c_members_arr,
        len(c_members_arr),
        c_cardinality_groups_arr,
        len(c_cardinality_groups_arr),
        c_cg_members_arr,
        len(c_cg_members_arr),
        cons_arr,
        len(cons_bytes),
        1 if simplify else 0,
        1 if no_ssr else 0,
        (1 if conversion else 0) | (2 if risky else 0),
        ctypes.byref(out_ptr),
        ctypes.byref(out_len),
        ctypes.byref(non_boolean),
    )
    _check(lib, rc)
    raw_dimacs = _take_buffer(lib, out_ptr, out_len)
    return non_boolean.as_dict(), raw_dimacs


def _recover_to_uvl(fn, data: bytes, optimize: bool, by_name: bool) -> str:
    lib = _get_lib()
    out_ptr = ctypes.c_void_p()
    out_len = ctypes.c_size_t()
    rc = fn(
        data,
        len(data),
        1 if optimize else 0,
        1 if by_name else 0,
        ctypes.byref(out_ptr),
        ctypes.byref(out_len),
    )
    _check(lib, rc)
    try:
        return ctypes.string_at(out_ptr, out_len.value).decode("utf-8")
    finally:
        lib.uvl_free_buffer(out_ptr, out_len)


def dimacs_to_uvl(
    dimacs_bytes: bytes, optimize: bool = False, by_name: bool = False
) -> str:
    """Recovers UVL text from DIMACS (`any2uvl`)."""
    return _recover_to_uvl(
        _get_lib().uvl_dimacs_to_uvl, dimacs_bytes, optimize, by_name
    )


def smt_to_uvl(smt_bytes: bytes, optimize: bool = False, by_name: bool = False) -> str:
    """Recovers UVL text from SMT-LIB 2, in the dialect of `uvl2smt`."""
    return _recover_to_uvl(_get_lib().uvl_smt_to_uvl, smt_bytes, optimize, by_name)


def _convert_to_uvl(fn, data: bytes) -> str:
    lib = _get_lib()
    out_ptr = ctypes.c_void_p()
    out_len = ctypes.c_size_t()
    rc = fn(data, len(data), ctypes.byref(out_ptr), ctypes.byref(out_len))
    _check(lib, rc)
    return _take_buffer(lib, out_ptr, out_len).decode("utf-8")


def quote_keyword_names(source: str) -> str:
    """`source` with every keyword that can only be a name in quotes. Source the
    Zig lexer cannot read comes back unchanged, for the caller's parser to
    report."""
    try:
        return _convert_to_uvl(_get_lib().uvl_quote_keywords, source.encode("utf-8"))
    except ValueError:
        return source


def featureide_to_uvl(xml_bytes: bytes) -> str:
    """Converts FeatureIDE XML to UVL text."""
    return _convert_to_uvl(_get_lib().uvl_featureide_to_uvl, xml_bytes)


def sxfm_to_uvl(sxfm_bytes: bytes) -> str:
    """Converts SXFM (S.P.L.O.T.) to UVL text."""
    return _convert_to_uvl(_get_lib().uvl_sxfm_to_uvl, sxfm_bytes)


def _write_legacy(fn, uvl_text: str, flags: int, limits=(0, 0)) -> str:
    lib = _get_lib()
    _set_limits(lib, limits)
    data = uvl_text.encode("utf-8")
    out_ptr = ctypes.c_void_p()
    out_len = ctypes.c_size_t()
    rc = fn(data, len(data), flags, ctypes.byref(out_ptr), ctypes.byref(out_len))
    _check(lib, rc)
    return _take_buffer(lib, out_ptr, out_len).decode("utf-8")


def uvl_to_featureide(
    uvl_text: str, conversion: bool = False, risky: bool = False, limits=(0, 0)
) -> str:
    """UVL to FeatureIDE XML, see `UVL.to_featureide`."""
    return _write_legacy(
        _get_lib().uvl_uvl_to_featureide,
        uvl_text,
        (1 if conversion else 0) | (2 if risky else 0),
        limits,
    )


def uvl_to_sxfm(
    uvl_text: str, conversion: bool = False, risky: bool = False, limits=(0, 0)
) -> str:
    """UVL to SXFM, see `UVL.to_sxfm`."""
    return _write_legacy(
        _get_lib().uvl_uvl_to_sxfm,
        uvl_text,
        (1 if conversion else 0) | (2 if risky else 0),
        limits,
    )
