///|
/// Scope graph build errors.
pub(all) suberror ScopeGraphBuildError {
  InvalidGraph(ScopeGraphError)
} derive(Eq, Show)

///|
/// Fig.17 builder helpers operate directly on `ScopeGraph` as mutable state,
/// with local symbols d/ds, e/e1/e2, bs, xs, s/s1/s2.
fn new_graph() -> ScopeGraph {
  new_scope_graph([], [], [])
}

///|
fn ScopeGraph::add_scope(self : ScopeGraph, parent_s? : Int) -> Int {
  let s = self.scopes.length()
  self.scopes.push(new_scope_node(s, parent_s, [], [], []))
  s
}

///|
fn ScopeGraph::add_decl(
  self : ScopeGraph,
  s : Int,
  x : String,
  assoc_s? : Int,
) -> Unit {
  let d = self.decls.length()
  self.decls.push(new_decl_node(d, x, s, assoc_s))
  self.scopes[s].decl_ids.push(d)
}

///|
fn ScopeGraph::add_ref(
  self : ScopeGraph,
  s : Int,
  x : String,
  is_import : Bool,
) -> Unit {
  let r = self.refs.length()
  self.refs.push(new_ref_node(r, x, s, is_import))
  self.scopes[s].ref_ids.push(r)
  if is_import {
    self.scopes[s].import_ref_ids.push(r)
  }
}

///|
fn ScopeGraph::rqid(self : ScopeGraph, xs : @lm.LmQid, s : Int) -> Unit {
  match xs {
    @lm.LmQid::Single(x) => self.add_ref(s, x, false)
    @lm.LmQid::Select(x, xs1) => {
      self.add_ref(s, x, false)
      let s1 = self.add_scope()
      self.add_ref(s1, x, true)
      self.rqid(xs1, s1)
    }
  }
}

///|
fn ScopeGraph::iqid(self : ScopeGraph, xs : @lm.LmQid, s : Int) -> Unit {
  match xs {
    @lm.LmQid::Single(x) => self.add_ref(s, x, true)
    @lm.LmQid::Select(_, xs1) => self.iqid(xs1, s)
  }
}

///|
fn ScopeGraph::recb(self : ScopeGraph, bs : Array[@lm.LmBind], s : Int) -> Unit {
  bs.each(b => {
    self.add_decl(s, b.name)
    self.exp(b.expr, s)
  })
}

///|
fn ScopeGraph::parb(
  self : ScopeGraph,
  bs : Array[@lm.LmBind],
  s : Int,
  s1 : Int,
) -> Unit {
  bs.each(b => {
    self.add_decl(s1, b.name)
    self.exp(b.expr, s)
  })
}

///|
fn ScopeGraph::seqb(self : ScopeGraph, bs : Array[@lm.LmBind], s : Int) -> Int {
  bs.fold(init=s, (s1, b) => {
    self.exp(b.expr, s1)
    let s2 = self.add_scope(parent_s=s1)
    self.add_decl(s2, b.name)
    s2
  })
}

///|
fn ScopeGraph::exp(self : ScopeGraph, e : @lm.LmExp, s : Int) -> Unit {
  match e {
    @lm.LmExp::Name(xs) => self.rqid(xs, s)
    @lm.LmExp::Fun(x, e1) | @lm.LmExp::Fix(x, e1) => {
      let s1 = self.add_scope(parent_s=s)
      self.add_decl(s1, x)
      self.exp(e1, s1)
    }
    @lm.LmExp::Let(bs, e1) => {
      let s1 = self.seqb(bs, s)
      self.exp(e1, s1)
    }
    @lm.LmExp::LetRec(bs, e1) => {
      let s1 = self.add_scope(parent_s=s)
      self.recb(bs, s1)
      self.exp(e1, s1)
    }
    @lm.LmExp::LetPar(bs, e1) => {
      let s1 = self.add_scope(parent_s=s)
      self.parb(bs, s, s1)
      self.exp(e1, s1)
    }
    @lm.LmExp::App(e1, e2) | @lm.LmExp::BinOp(e1, _, e2) => {
      self.exp(e1, s)
      self.exp(e2, s)
    }
    @lm.LmExp::IntLit(_) => ()
  }
}

///|
fn ScopeGraph::dec(self : ScopeGraph, d : @lm.LmDecl, s : Int) -> Unit {
  match d {
    @lm.LmDecl::ModuleDecl(x, ds) => {
      let s1 = self.add_scope(parent_s=s)
      self.add_decl(s, x, assoc_s=s1)
      self.recd(ds, s1)
    }
    @lm.LmDecl::ImportDecl(xs) => {
      self.rqid(xs, s)
      self.iqid(xs, s)
    }
    @lm.LmDecl::DefDecl(x, e) => {
      self.add_decl(s, x)
      self.exp(e, s)
    }
  }
}

///|
fn ScopeGraph::recd(self : ScopeGraph, ds : Array[@lm.LmDecl], s : Int) -> Unit {
  ds.each(d => self.dec(d, s))
}

///|
fn ensure_valid_graph(graph : ScopeGraph) -> Unit raise ScopeGraphBuildError {
  graph.validate() catch {
    err => raise ScopeGraphBuildError::InvalidGraph(err)
  }
}

///|
fn ScopeGraph::prog(p : @lm.LmProgram) -> ScopeGraph raise ScopeGraphBuildError {
  let g = new_graph()
  let s = g.add_scope()
  g.recd(p.decls, s)
  ensure_valid_graph(g)
  g
}

///|
/// Build a scope graph from LM AST (M2 coverage).
pub fn build_scope_graph_from_lm(
  program : @lm.LmProgram,
) -> ScopeGraph raise ScopeGraphBuildError {
  ScopeGraph::prog(program)
}
