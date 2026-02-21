///|
/// Scope node in a scope graph.
/// IDs are compact Int indices in their corresponding arrays.
pub(all) struct ScopeNode {
  id : Int
  parent : Int?
  decl_ids : Array[Int]
  ref_ids : Array[Int]
  import_ref_ids : Array[Int]
} derive(Eq, Show)

///|
/// Declaration node.
/// `assoc_scope_id` is present for module-like declarations.
pub(all) struct DeclNode {
  id : Int
  name : String
  scope_id : Int
  assoc_scope_id : Int?
} derive(Eq, Show)

///|
/// Reference node.
pub(all) struct RefNode {
  id : Int
  name : String
  scope_id : Int
  is_import : Bool
} derive(Eq, Show)

///|
/// Core graph container.
pub(all) struct ScopeGraph {
  scopes : Array[ScopeNode]
  decls : Array[DeclNode]
  refs : Array[RefNode]
} derive(Eq, Show)

///|
pub fn new_scope_node(
  id : Int,
  parent : Int?,
  decl_ids : Array[Int],
  ref_ids : Array[Int],
  import_ref_ids : Array[Int],
) -> ScopeNode {
  ScopeNode::{ id, parent, decl_ids, ref_ids, import_ref_ids }
}

///|
pub fn new_decl_node(
  id : Int,
  name : String,
  scope_id : Int,
  assoc_scope_id : Int?,
) -> DeclNode {
  DeclNode::{ id, name, scope_id, assoc_scope_id }
}

///|
pub fn new_ref_node(
  id : Int,
  name : String,
  scope_id : Int,
  is_import : Bool,
) -> RefNode {
  RefNode::{ id, name, scope_id, is_import }
}

///|
pub fn new_scope_graph(
  scopes : Array[ScopeNode],
  decls : Array[DeclNode],
  refs : Array[RefNode],
) -> ScopeGraph {
  ScopeGraph::{ scopes, decls, refs }
}

///|
pub fn ScopeGraph::scope_count(self : ScopeGraph) -> Int {
  self.scopes.length()
}

///|
pub fn ScopeGraph::decl_count(self : ScopeGraph) -> Int {
  self.decls.length()
}

///|
pub fn ScopeGraph::ref_count(self : ScopeGraph) -> Int {
  self.refs.length()
}
