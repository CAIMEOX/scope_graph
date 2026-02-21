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
type ImportsI = @ihashset.HashSet[Int]

///|
type ScopesS = @ihashset.HashSet[Int]

///|
fn empty_decl_set() -> DeclSet {
  @ihashset.new()
}

///|
fn empty_env() -> ResolveEnv {
  @ihashmap.new()
}

///|
fn empty_imports_i() -> ImportsI {
  @ihashset.new()
}

///|
fn empty_scopes_s() -> ScopesS {
  @ihashset.new()
}

///|
fn env_get(env : ResolveEnv, name : String) -> DeclSet {
  env.get(name).unwrap_or(empty_decl_set())
}

///|
/// $$E_1 / E_2 = E_1 \cup \{x_i^D \in E_2 \mid \nexists x_j^D \in E_1\}$$
fn shadow(left : ResolveEnv, right : ResolveEnv) -> ResolveEnv {
  right.fold(init=left, (acc, name, decl_set) => {
    if acc.contains(name) {
      acc
    } else {
      acc.add(name, decl_set)
    }
  })
}

///|
/// Pointwise set union on environments.
fn union_env(left : ResolveEnv, right : ResolveEnv) -> ResolveEnv {
  right.fold(init=left, (acc, name, decl_set) => {
    guard acc.get(name) is Some(existing) else { acc.add(name, decl_set) }
    acc.add(name, existing.union(decl_set))
  })
}

///|
/// Fig.18 symbol mapping:
/// - `i` is seen import-set $I$
/// - `s_seen` is seen scope-set $S$
/// - `s` is current scope
/// - `r` is a reference id ($x_i^R$)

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
/// $$\mathrm{EnvD}[I,S](s)=\begin{cases}\varnothing & s \in S\\D(s)&\text{otherwise}\end{cases}$$
fn ScopeGraph::env_d(
  self : ScopeGraph,
  s_seen : ScopesS,
  s : Int,
) -> ResolveEnv {
  guard not(s_seen.contains(s)) else { empty_env() }
  self.scopes[s].decl_ids.fold(init=empty_env(), (env, decl_id) => {
    let decl = self.decls[decl_id]
    let current = env_get(env, decl.name)
    env.add(decl.name, current.add(decl_id))
  })
}

///|
/// $$\mathrm{EnvI}[I,S](s)=\begin{cases}
/// \varnothing & s \in S \\
/// \bigcup\{\mathrm{EnvL}[I,\{s\}\cup S](s') \mid y_i^R \in I(s)\setminus I \land y_j^{D:s'} \in \mathrm{Res}[I](y_i^R)\}
/// \end{cases}$$
fn ScopeGraph::env_i(
  self : ScopeGraph,
  i : ImportsI,
  s_seen : ScopesS,
  s : Int,
) -> ResolveEnv raise ScopeGraphResolveError {
  guard not(s_seen.contains(s)) else { empty_env() }
  let next_s_seen = s_seen.add(s)
  self.scopes[s].import_ref_ids.fold(init=empty_env(), (imports_env, y_i_r) => {
    if i.contains(y_i_r) {
      return imports_env
    }

    let res_y_i = self.res(y_i_r, i)
    let mut imported_env = empty_env()
    res_y_i.each(decl_id => {
      guard self.decls[decl_id].assoc_scope_id is Some(s1) else { () }
      imported_env = union_env(imported_env, self.env_l(i, next_s_seen, s1))
    })
    union_env(imports_env, imported_env)
  })
}

///|
/// $$\mathrm{EnvP}[I,S](s)=\begin{cases}
/// \varnothing & s \in S \\
/// \mathrm{EnvV}[I,\{s\}\cup S](P(s)) & \text{if } P(s)\text{ exists}
/// \end{cases}$$
fn ScopeGraph::env_p(
  self : ScopeGraph,
  i : ImportsI,
  s_seen : ScopesS,
  s : Int,
) -> ResolveEnv raise ScopeGraphResolveError {
  guard not(s_seen.contains(s)) else { empty_env() }
  guard self.scopes[s].parent is Some(p_s) else { empty_env() }
  self.env_v(i, s_seen.add(s), p_s)
}

///|
/// $$\mathrm{EnvL}[I,S](s)=\mathrm{EnvD}[I,S](s) \,/\, \mathrm{EnvI}[I,S](s)$$
fn ScopeGraph::env_l(
  self : ScopeGraph,
  i : ImportsI,
  s_seen : ScopesS,
  s : Int,
) -> ResolveEnv raise ScopeGraphResolveError {
  shadow(self.env_d(s_seen, s), self.env_i(i, s_seen, s))
}

///|
/// $$\mathrm{EnvV}[I,S](s)=\mathrm{EnvL}[I,S](s) \,/\, \mathrm{EnvP}[I,S](s)$$
fn ScopeGraph::env_v(
  self : ScopeGraph,
  i : ImportsI,
  s_seen : ScopesS,
  s : Int,
) -> ResolveEnv raise ScopeGraphResolveError {
  shadow(self.env_l(i, s_seen, s), self.env_p(i, s_seen, s))
}

///|
/// $$\mathrm{Res}[I](x_i^R)=\{x_j^D \mid \exists s.\ x_i^R\in R(s)\land x_j^D\in\mathrm{EnvV}[I,\varnothing](s)\}$$
fn ScopeGraph::res(
  self : ScopeGraph,
  r : Int,
  i : ImportsI,
) -> DeclSet raise ScopeGraphResolveError {
  if !self.is_valid_ref_id(r) {
    raise ScopeGraphResolveError::InvalidRefId(ref_id=r)
  }
  let x_i_r = self.refs[r]
  let env_v = self.env_v(i.add(r), empty_scopes_s(), x_i_r.scope_id)
  env_get(env_v, x_i_r.name)
}

///|
/// Resolve one reference to zero/one/many declarations.
pub fn ScopeGraph::resolve_ref(
  self : ScopeGraph,
  ref_id : Int,
) -> DeclSet raise ScopeGraphResolveError {
  self.ensure_valid_for_resolution()
  self.res(ref_id, empty_imports_i())
}

///|
pub fn ScopeGraph::resolve_all(
  self : ScopeGraph,
) -> Array[ResolutionResult] raise ScopeGraphResolveError {
  self.ensure_valid_for_resolution()
  self.refs.mapi((ref_id, ref_node) => ResolutionResult::{
    ref_id,
    name: ref_node.name,
    decl_ids: self.res(ref_id, empty_imports_i()),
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
      match result.decl_ids.length() {
        0 =>
          ResolveSummary::{
            unresolved_refs: acc.unresolved_refs + 1,
            ambiguous_refs: acc.ambiguous_refs,
            unique_refs: acc.unique_refs,
          }
        1 =>
          ResolveSummary::{
            unresolved_refs: acc.unresolved_refs,
            ambiguous_refs: acc.ambiguous_refs,
            unique_refs: acc.unique_refs + 1,
          }
        _ =>
          ResolveSummary::{
            unresolved_refs: acc.unresolved_refs,
            ambiguous_refs: acc.ambiguous_refs + 1,
            unique_refs: acc.unique_refs,
          }
      }
    },
  )
}
