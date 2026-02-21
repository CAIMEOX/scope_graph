///|
pub(all) suberror ScopeGraphResolveError {
  InvalidRefId(ref_id~ : Int)
  InvalidGraph(ScopeGraphError)
} derive(Eq, Show)

///|
pub(all) struct ResolutionResult {
  ref_id : Int
  name : String
  decl_ids : @ihashset.HashSet[Int]
} derive(Eq, Show)

///|
pub(all) struct ResolveSummary {
  unresolved_refs : Int
  ambiguous_refs : Int
  unique_refs : Int
} derive(Eq, Show)

///|
type DeclSet = @ihashset.HashSet[Int]

///|
type ResolveEnv = @ihashmap.HashMap[String, DeclSet]

///|
type SeenImports = @ihashset.HashSet[Int]

///|
type SeenScopes = @ihashset.HashSet[Int]

///|
fn empty_decl_set() -> DeclSet {
  @ihashset.new()
}

///|
fn empty_env() -> ResolveEnv {
  @ihashmap.new()
}

///|
fn empty_seen_imports() -> SeenImports {
  @ihashset.new()
}

///|
fn empty_seen_scopes() -> SeenScopes {
  @ihashset.new()
}

///|
fn env_get(env : ResolveEnv, name : String) -> DeclSet {
  guard env.get(name) is Some(decl_set) else { return empty_decl_set() }
  decl_set
}

///|
/// Shadowing: keep names from `left`; only add missing names from `right`.
fn env_shadow(left : ResolveEnv, right : ResolveEnv) -> ResolveEnv {
  right.fold(init=left, (acc, name, decl_set) => {
    if acc.contains(name) {
      acc
    } else {
      acc.add(name, decl_set)
    }
  })
}

///|
/// Union merge: declarations of same name are set-unioned.
fn env_union(left : ResolveEnv, right : ResolveEnv) -> ResolveEnv {
  right.fold(init=left, (acc, name, decl_set) => {
    guard acc.get(name) is Some(existing) else {
      return acc.add(name, decl_set)
    }
    acc.add(name, existing.union(decl_set))
  })
}

///|
fn ScopeGraph::is_valid_ref_id(self : ScopeGraph, ref_id : Int) -> Bool {
  ref_id >= 0 && ref_id < self.refs.length()
}

///|
fn ScopeGraph::ensure_valid_for_resolution(
  self : ScopeGraph,
) -> Unit raise ScopeGraphResolveError {
  self.validate() catch {
    err => raise ScopeGraphResolveError::InvalidGraph(err)
  }
}

///|
fn ScopeGraph::env_d(
  self : ScopeGraph,
  seen_scopes : SeenScopes,
  scope_id : Int,
) -> ResolveEnv {
  if seen_scopes.contains(scope_id) {
    return empty_env()
  }
  self.scopes[scope_id].decl_ids.fold(init=empty_env(), (env, decl_id) => {
    let decl = self.decls[decl_id]
    let current = env_get(env, decl.name)
    env.add(decl.name, current.add(decl_id))
  })
}

///|
fn ScopeGraph::env_i(
  self : ScopeGraph,
  seen_imports : SeenImports,
  seen_scopes : SeenScopes,
  scope_id : Int,
) -> ResolveEnv raise ScopeGraphResolveError {
  if seen_scopes.contains(scope_id) {
    return empty_env()
  }
  let next_seen_scopes = seen_scopes.add(scope_id)

  self.scopes[scope_id].import_ref_ids.fold(init=empty_env(), (
    imports_env,
    ref_id,
  ) => {
    if seen_imports.contains(ref_id) {
      return imports_env
    }

    let resolved_decls = self.resolve_ref_with_seen(ref_id, seen_imports)
    let mut imported_env = empty_env()
    resolved_decls.each(decl_id => {
      guard self.decls[decl_id].assoc_scope_id is Some(imported_scope_id) else {
        return ()
      }
      imported_env = env_union(
        imported_env,
        self.env_l(seen_imports, next_seen_scopes, imported_scope_id),
      )
    })
    env_union(imports_env, imported_env)
  })
}

///|
fn ScopeGraph::env_p(
  self : ScopeGraph,
  seen_imports : SeenImports,
  seen_scopes : SeenScopes,
  scope_id : Int,
) -> ResolveEnv raise ScopeGraphResolveError {
  if seen_scopes.contains(scope_id) {
    return empty_env()
  }
  guard self.scopes[scope_id].parent is Some(parent_id) else {
    return empty_env()
  }
  self.env_v(seen_imports, seen_scopes.add(scope_id), parent_id)
}

///|
fn ScopeGraph::env_l(
  self : ScopeGraph,
  seen_imports : SeenImports,
  seen_scopes : SeenScopes,
  scope_id : Int,
) -> ResolveEnv raise ScopeGraphResolveError {
  env_shadow(
    self.env_d(seen_scopes, scope_id),
    self.env_i(seen_imports, seen_scopes, scope_id),
  )
}

///|
fn ScopeGraph::env_v(
  self : ScopeGraph,
  seen_imports : SeenImports,
  seen_scopes : SeenScopes,
  scope_id : Int,
) -> ResolveEnv raise ScopeGraphResolveError {
  env_shadow(
    self.env_l(seen_imports, seen_scopes, scope_id),
    self.env_p(seen_imports, seen_scopes, scope_id),
  )
}

///|
fn ScopeGraph::resolve_ref_with_seen(
  self : ScopeGraph,
  ref_id : Int,
  seen_imports : SeenImports,
) -> DeclSet raise ScopeGraphResolveError {
  if !self.is_valid_ref_id(ref_id) {
    raise ScopeGraphResolveError::InvalidRefId(ref_id~)
  }

  let ref_node = self.refs[ref_id]
  let visible_env = self.env_v(
    seen_imports.add(ref_id),
    empty_seen_scopes(),
    ref_node.scope_id,
  )
  env_get(visible_env, ref_node.name)
}

///|
/// Resolve one reference to zero/one/many declarations.
pub fn ScopeGraph::resolve_ref(
  self : ScopeGraph,
  ref_id : Int,
) -> DeclSet raise ScopeGraphResolveError {
  self.ensure_valid_for_resolution()
  self.resolve_ref_with_seen(ref_id, empty_seen_imports())
}

///|
pub fn ScopeGraph::resolve_all(
  self : ScopeGraph,
) -> Array[ResolutionResult] raise ScopeGraphResolveError {
  self.ensure_valid_for_resolution()
  self.refs.mapi((ref_id, ref_node) => ResolutionResult::{
    ref_id,
    name: ref_node.name,
    decl_ids: self.resolve_ref_with_seen(ref_id, empty_seen_imports()),
  })
}

///|
pub fn ScopeGraph::summarize(
  self : ScopeGraph,
) -> ResolveSummary raise ScopeGraphResolveError {
  self
  .resolve_all()
  .fold(
    init=ResolveSummary::{
      unresolved_refs: 0,
      ambiguous_refs: 0,
      unique_refs: 0,
    },
    (acc, result) => {
      let n = result.decl_ids.length()
      if n == 0 {
        ResolveSummary::{
          unresolved_refs: acc.unresolved_refs + 1,
          ambiguous_refs: acc.ambiguous_refs,
          unique_refs: acc.unique_refs,
        }
      } else if n == 1 {
        ResolveSummary::{
          unresolved_refs: acc.unresolved_refs,
          ambiguous_refs: acc.ambiguous_refs,
          unique_refs: acc.unique_refs + 1,
        }
      } else {
        ResolveSummary::{
          unresolved_refs: acc.unresolved_refs,
          ambiguous_refs: acc.ambiguous_refs + 1,
          unique_refs: acc.unique_refs,
        }
      }
    },
  )
}
