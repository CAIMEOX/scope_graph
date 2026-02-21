///|
pub(all) suberror ScopeGraphError {
  ScopeIdMismatch(index~ : Int, actual~ : Int)
  InvalidParent(scope~ : Int, parent~ : Int)
  ParentCycle(scope~ : Int)
  ImportRefNotInScopeRefs(scope~ : Int, ref_id~ : Int)
  InvalidDeclIdInScope(scope~ : Int, decl_id~ : Int)
  InvalidRefIdInScope(scope~ : Int, ref_id~ : Int)
  DeclIdMismatch(index~ : Int, actual~ : Int)
  RefIdMismatch(index~ : Int, actual~ : Int)
  InvalidDeclScope(decl_id~ : Int, scope~ : Int)
  InvalidRefScope(ref_id~ : Int, scope~ : Int)
  InvalidAssocScope(decl_id~ : Int, scope~ : Int)
  DeclOwnerNotUnique(decl_id~ : Int, count~ : Int)
  RefOwnerNotUnique(ref_id~ : Int, count~ : Int)
  DeclMissingFromOwnerScope(decl_id~ : Int, scope~ : Int)
  RefMissingFromOwnerScope(ref_id~ : Int, scope~ : Int)
  ImportFlagMismatch(ref_id~ : Int, scope~ : Int)
} derive(Eq, Show)

///|
type OwnerCounts = @ihashmap.HashMap[Int, Int]

///|
fn is_valid_scope_id(graph : ScopeGraph, scope_id : Int) -> Bool {
  scope_id >= 0 && scope_id < graph.scopes.length()
}

///|
fn is_valid_decl_id(graph : ScopeGraph, decl_id : Int) -> Bool {
  decl_id >= 0 && decl_id < graph.decls.length()
}

///|
fn is_valid_ref_id(graph : ScopeGraph, ref_id : Int) -> Bool {
  ref_id >= 0 && ref_id < graph.refs.length()
}

///|
fn increment_owner_count(counts : OwnerCounts, id : Int) -> OwnerCounts {
  guard counts.get(id) is Some(current) else { return counts.add(id, 1) }
  counts.add(id, current + 1)
}

///|
fn owner_count(counts : OwnerCounts, id : Int) -> Int {
  guard counts.get(id) is Some(count) else { return 0 }
  count
}

///|
fn walk_parent_chain(
  graph : ScopeGraph,
  current : Int?,
  seen : @ihashset.HashSet[Int],
  origin_scope : Int,
) -> Unit raise ScopeGraphError {
  guard current is Some(scope_id) else { return () }
  if !is_valid_scope_id(graph, scope_id) {
    raise ScopeGraphError::InvalidParent(scope=origin_scope, parent=scope_id)
  }
  if seen.contains(scope_id) {
    raise ScopeGraphError::ParentCycle(scope=origin_scope)
  }
  walk_parent_chain(
    graph,
    graph.scopes[scope_id].parent,
    seen.add(scope_id),
    origin_scope,
  )
}

///|
fn ensure_no_parent_cycle(
  graph : ScopeGraph,
  scope_id : Int,
) -> Unit raise ScopeGraphError {
  walk_parent_chain(
    graph,
    graph.scopes[scope_id].parent,
    @ihashset.new().add(scope_id),
    scope_id,
  )
}

///|
fn ensure_import_subset(scope : ScopeNode) -> Unit raise ScopeGraphError {
  scope.import_ref_ids.each(ref_id => {
    if !scope.ref_ids.contains(ref_id) {
      raise ScopeGraphError::ImportRefNotInScopeRefs(scope=scope.id, ref_id~)
    }
  })
}

///|
fn ScopeGraph::validate_scope_nodes(
  self : ScopeGraph,
) -> Unit raise ScopeGraphError {
  self.scopes.eachi((idx, scope) => {
    if scope.id != idx {
      raise ScopeGraphError::ScopeIdMismatch(index=idx, actual=scope.id)
    }
    guard scope.parent is Some(parent_id) else {
      ensure_no_parent_cycle(self, scope.id)
      ensure_import_subset(scope)
      return ()
    }
    if !is_valid_scope_id(self, parent_id) {
      raise ScopeGraphError::InvalidParent(scope=scope.id, parent=parent_id)
    }
    ensure_no_parent_cycle(self, scope.id)
    ensure_import_subset(scope)
  })
}

///|
fn ScopeGraph::decl_owner_counts(
  self : ScopeGraph,
) -> OwnerCounts raise ScopeGraphError {
  self.scopes.fold(init=@ihashmap.new(), (counts, scope) => {
    scope.decl_ids.fold(init=counts, (next_counts, decl_id) => {
      if !is_valid_decl_id(self, decl_id) {
        raise ScopeGraphError::InvalidDeclIdInScope(scope=scope.id, decl_id~)
      }
      increment_owner_count(next_counts, decl_id)
    })
  })
}

///|
fn ScopeGraph::ref_owner_counts(
  self : ScopeGraph,
) -> OwnerCounts raise ScopeGraphError {
  self.scopes.fold(init=@ihashmap.new(), (counts, scope) => {
    scope.ref_ids.fold(init=counts, (next_counts, ref_id) => {
      if !is_valid_ref_id(self, ref_id) {
        raise ScopeGraphError::InvalidRefIdInScope(scope=scope.id, ref_id~)
      }
      increment_owner_count(next_counts, ref_id)
    })
  })
}

///|
fn ScopeGraph::validate_decl_nodes(
  self : ScopeGraph,
  decl_counts : OwnerCounts,
) -> Unit raise ScopeGraphError {
  self.decls.eachi((idx, decl) => {
    if decl.id != idx {
      raise ScopeGraphError::DeclIdMismatch(index=idx, actual=decl.id)
    }
    if !is_valid_scope_id(self, decl.scope_id) {
      raise ScopeGraphError::InvalidDeclScope(decl_id=idx, scope=decl.scope_id)
    }
    let count = owner_count(decl_counts, idx)
    if count != 1 {
      raise ScopeGraphError::DeclOwnerNotUnique(decl_id=idx, count~)
    }

    let owner_scope = self.scopes[decl.scope_id]
    if !owner_scope.decl_ids.contains(idx) {
      raise ScopeGraphError::DeclMissingFromOwnerScope(
        decl_id=idx,
        scope=decl.scope_id,
      )
    }

    guard decl.assoc_scope_id is Some(named_scope_id) else { return () }
    if !is_valid_scope_id(self, named_scope_id) {
      raise ScopeGraphError::InvalidAssocScope(
        decl_id=idx,
        scope=named_scope_id,
      )
    }
  })
}

///|
fn ScopeGraph::validate_ref_nodes(
  self : ScopeGraph,
  ref_counts : OwnerCounts,
) -> Unit raise ScopeGraphError {
  self.refs.eachi((idx, ref_node) => {
    if ref_node.id != idx {
      raise ScopeGraphError::RefIdMismatch(index=idx, actual=ref_node.id)
    }
    if !is_valid_scope_id(self, ref_node.scope_id) {
      raise ScopeGraphError::InvalidRefScope(
        ref_id=idx,
        scope=ref_node.scope_id,
      )
    }
    let count = owner_count(ref_counts, idx)
    if count != 1 {
      raise ScopeGraphError::RefOwnerNotUnique(ref_id=idx, count~)
    }

    let owner_scope = self.scopes[ref_node.scope_id]
    if !owner_scope.ref_ids.contains(idx) {
      raise ScopeGraphError::RefMissingFromOwnerScope(
        ref_id=idx,
        scope=ref_node.scope_id,
      )
    }

    let in_import_set = owner_scope.import_ref_ids.contains(idx)
    if in_import_set != ref_node.is_import {
      raise ScopeGraphError::ImportFlagMismatch(
        ref_id=idx,
        scope=ref_node.scope_id,
      )
    }
  })
}

///|
/// Validate scope-graph invariants from Fig. 1.
pub fn ScopeGraph::validate(self : ScopeGraph) -> Unit raise ScopeGraphError {
  self.validate_scope_nodes()
  let decl_counts = self.decl_owner_counts()
  let ref_counts = self.ref_owner_counts()
  self.validate_decl_nodes(decl_counts)
  self.validate_ref_nodes(ref_counts)
}

///|
pub fn ScopeGraph::is_well_formed(self : ScopeGraph) -> Bool {
  try self.validate() catch {
    _ => false
  } noraise {
    _ => true
  }
}
