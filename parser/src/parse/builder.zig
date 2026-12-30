const std = @import("std");
const Allocator = std.mem.Allocator;
const constraint = @import("constraint");

pub const ChildType = enum { mandatory, optional };

pub const ChildEdge = struct {
    name: []const u8,
    kind: ChildType,
};

pub const GroupKind = enum { or_group, xor_group, mandatory_children, optional_children };

pub const GroupEntry = struct {
    kind: GroupKind,
    members: std.ArrayList([]const u8) = .empty,
};

pub const AttributeEntry = struct {
    key: []const u8,
    /// The value as written. A bare key such as `abstract` has no entry.
    value: []const u8,
};

/// One item between a feature's braces, as written. Only the JSON model uses
/// these: CNF and SMT-LIB go by `attributes`.
pub const SourceAttribute = union(enum) {
    /// `key`, `key value` or `key [vector]`.
    value: struct { key: []const u8, value: ?[]const u8 },
    /// `constraint c` or `constraints [c, d]`: a run of
    /// `Builder.feature_local_constraints`.
    constraints: struct { first: usize, count: usize, is_list: bool },
};

/// A parsed `[min..max]` / `[min..*]` / `[n]` cardinality literal.
/// `max = null` means unbounded (`*`).
pub const CardinalityRange = struct { min: u32, max: ?u32 };

/// One `[min..max]` group. Its members are also plain optional children, so
/// the bound only takes effect through `--conversion`.
pub const CardinalityGroup = struct {
    parent: []const u8,
    members: std.ArrayList([]const u8) = .empty,
    range: CardinalityRange,
};

/// One feature-local `constraint <expr>` or one item of `constraints [...]`.
/// Only `--conversion` adds it to the constraints.
pub const FeatureLocalConstraint = struct {
    feature: []const u8,
    node: ?*constraint.Node,
    full: *constraint.Node,
    text: []const u8,
    text_line: u32,
    saw_dot: bool,
    saw_comparison: bool,
    saw_bool_op: bool,
};

/// How much a conversion that can blow up may produce. Set per thread by the
/// tools (`--max-clauses`, `--max-instances`, which need `--risky`); zero
/// means the default.
pub const Limits = struct {
    /// Clauses for one group or one constraint.
    max_clauses: usize = 100_000,
    /// Features in a model once feature cardinality is expanded.
    max_instances: usize = 10_000,

    /// Partial selections explored for one `sum`/`avg`.
    pub fn states(l: Limits) usize {
        return 2 * l.max_clauses;
    }
    /// Literals over all clauses of one constraint.
    pub fn literals(l: Limits) usize {
        return 50 * l.max_clauses;
    }
    /// Copies of constraints made for clones.
    pub fn copies(l: Limits) usize {
        return 10 * l.max_instances;
    }
};

pub threadlocal var limits: Limits = .{};

pub fn setLimits(max_clauses: usize, max_instances: usize) void {
    limits = .{};
    if (max_clauses > 0) limits.max_clauses = max_clauses;
    if (max_instances > 0) limits.max_instances = max_instances;
}

pub const HInfo = struct {
    children: std.ArrayList(ChildEdge) = .empty,
    groups: std.ArrayList(*GroupEntry) = .empty,
    parent: ?[]const u8 = null,
    /// `cardinality [m..n]` on the feature itself (clone multiplicity).
    cardinality: ?CardinalityRange = null,
    /// The type keyword as written (`String`, `Boolean`, `Integer`, `Real`).
    feature_type: ?[]const u8 = null,
    attributes: std.ArrayList(AttributeEntry) = .empty,
    written: std.ArrayList(SourceAttribute) = .empty,
    /// `{abstract}` or `{abstract true}`, kept apart from `attributes`.
    is_abstract: bool = false,
};

fn attributeValue(b: *const Builder, feature: []const u8, key: []const u8) ?[]const u8 {
    const info = b.hierarchy.get(feature) orelse return null;
    for (info.attributes.items) |a| {
        if (std.mem.eql(u8, a.key, key)) return a.value;
    }
    return null;
}

fn isNumber(value: []const u8) bool {
    if (value.len == 0) return false;
    _ = std.fmt.parseFloat(f64, value) catch return false;
    return true;
}

fn collectCarriers(alloc: Allocator, b: *const Builder, feature: []const u8, key: []const u8, out: *std.ArrayList([]const u8)) !void {
    if (attributeValue(b, feature, key)) |v| {
        if (isNumber(v)) try out.append(alloc, feature);
    }
    const info = b.hierarchy.get(feature) orelse return;
    for (info.children.items) |edge| try collectCarriers(alloc, b, edge.name, key, out);
}

/// The features `sum`/`avg` range over: those declaring `agg.arg` with a
/// numeric value, restricted to `agg.scope` and its descendants if given.
pub fn aggregateCarriers(alloc: Allocator, b: *const Builder, agg: constraint.Aggregate) ![]const []const u8 {
    var out = std.ArrayList([]const u8).empty;
    if (agg.scope) |s| {
        try collectCarriers(alloc, b, s, agg.arg, &out);
    } else for (b.ordered_features.items) |f| {
        if (attributeValue(b, f, agg.arg)) |v| {
            if (isNumber(v)) try out.append(alloc, f);
        }
    }
    return out.items;
}

/// Collects the feature hierarchy while the parser walks the features
/// section. Cardinality groups do not open a group here, their members are
/// plain optional children.
pub const Builder = struct {
    alloc: Allocator,
    root: ?[]const u8 = null,
    hierarchy: std.StringHashMap(HInfo),
    features: std.StringHashMap(void),
    current_feature: ?[]const u8 = null,
    feature_stack: std.ArrayList(?[]const u8) = .empty,
    current_group: ?*GroupEntry = null,
    /// The enclosing features' `current_group`s. A group only ever owns its
    /// direct features, never those nested further down.
    group_stack: std.ArrayList(?*GroupEntry) = .empty,
    /// The features in document order. `features` is the unordered set for
    /// membership checks.
    ordered_features: std.ArrayList([]const u8) = .empty,

    /// Counts of constructs above the Boolean language level, grouped into
    /// the tiers of README.md#non-boolean-constructs. Tier 1 is
    /// `cardinality_group_count`, `constraint_attribute_count` and
    /// `cardinality_feature_count`, tier 3 is `typed_feature_count` and
    /// `attributed_feature_count`. Tier 2 (comparison constraints) is counted
    /// where the constraints are converted.
    cardinality_group_count: usize = 0,
    constraint_attribute_count: usize = 0,
    cardinality_feature_count: usize = 0,
    typed_feature_count: usize = 0,
    attributed_feature_count: usize = 0,

    /// Filled while parsing, used only by `--conversion`.
    cardinality_groups: std.ArrayList(CardinalityGroup) = .empty,
    feature_local_constraints: std.ArrayList(FeatureLocalConstraint) = .empty,

    pub fn init(alloc: Allocator) Builder {
        return .{
            .alloc = alloc,
            .hierarchy = std.StringHashMap(HInfo).init(alloc),
            .features = std.StringHashMap(void).init(alloc),
        };
    }

    pub fn startFeature(b: *Builder, name: []const u8) !void {
        if (b.root == null) b.root = name;

        const gop = try b.hierarchy.getOrPut(name);
        if (!gop.found_existing) {
            gop.value_ptr.* = HInfo{ .parent = b.current_feature };
        }
        try b.features.put(name, {});
        try b.ordered_features.append(b.alloc, name);

        var child_kind: ChildType = .optional;
        if (b.current_group) |g| {
            if (g.kind == .mandatory_children) child_kind = .mandatory;
            try g.members.append(b.alloc, name);
        }

        if (b.current_feature) |cf| {
            const info = b.hierarchy.getPtr(cf).?;
            try info.children.append(b.alloc, .{ .name = name, .kind = child_kind });
        }

        try b.feature_stack.append(b.alloc, b.current_feature);
        b.current_feature = name;
        try b.group_stack.append(b.alloc, b.current_group);
        b.current_group = null;
    }

    pub fn setFeatureType(b: *Builder, name: []const u8, type_text: []const u8) void {
        const info = b.hierarchy.getPtr(name) orelse return;
        info.feature_type = type_text;
    }

    pub fn markAbstract(b: *Builder, name: []const u8) void {
        if (b.hierarchy.getPtr(name)) |info| info.is_abstract = true;
    }

    pub fn addAttribute(b: *Builder, name: []const u8, key: []const u8, value: []const u8) !void {
        const info = b.hierarchy.getPtr(name) orelse return;
        try info.attributes.append(b.alloc, .{ .key = key, .value = value });
    }

    pub fn endFeature(b: *Builder) void {
        if (b.feature_stack.pop()) |prev| {
            b.current_feature = prev;
        } else {
            b.current_feature = null;
        }
        b.current_group = b.group_stack.pop() orelse null;
    }

    pub fn startGroup(b: *Builder, kind: GroupKind) !void {
        const cf = b.current_feature orelse return;
        const g = try b.alloc.create(GroupEntry);
        g.* = .{ .kind = kind };
        b.current_group = g;
        const info = b.hierarchy.getPtr(cf).?;
        try info.groups.append(b.alloc, g);
    }

    pub fn endGroup(b: *Builder) void {
        b.current_group = null;
    }
};

test "plain hierarchy: mandatory child + or-group siblings" {
    var arena = std.heap.ArenaAllocator.init(std.testing.allocator);
    defer arena.deinit();
    const alloc = arena.allocator();
    var b = Builder.init(alloc);

    try b.startFeature("Root");
    try b.startGroup(.mandatory_children);
    try b.startFeature("A");
    b.endFeature();
    b.endGroup();
    try b.startGroup(.or_group);
    try b.startFeature("B");
    b.endFeature();
    try b.startFeature("C");
    b.endFeature();
    b.endGroup();
    b.endFeature();

    try std.testing.expectEqualStrings("Root", b.root.?);
    const root_info = b.hierarchy.get("Root").?;
    try std.testing.expectEqual(@as(usize, 3), root_info.children.items.len);
    try std.testing.expectEqual(ChildType.mandatory, root_info.children.items[0].kind);
    try std.testing.expectEqual(ChildType.optional, root_info.children.items[1].kind);
    try std.testing.expectEqual(@as(usize, 2), root_info.groups.items.len);
    try std.testing.expectEqual(GroupKind.or_group, root_info.groups.items[1].kind);
    try std.testing.expectEqual(@as(usize, 2), root_info.groups.items[1].members.items.len);
}
