///|
/// Scope graph build errors.
pub(all) suberror ScopeGraphBuildError {
  InvalidGraph(ScopeGraphError)
} derive(Eq, Show)

///|
/// Notation aligned with Fig.17: prog/recd/dec/exp/rqid/iqid/recb/parb/seqb
/// with local symbols d/ds, e/e1/e2, bs, xs, s/s1/s2.
priv struct GraphBuilder {
  scopes : Array[ScopeNode]
  decls : Array[DeclNode]
  refs : Array[RefNode]
}

///|
fn GraphBuilder::new() -> GraphBuilder {
  GraphBuilder::{ scopes: [], decls: [], refs: [] }
}

///|
fn GraphBuilder::add_scope(self : GraphBuilder, parent_s? : Int) -> Int {
  let s = self.scopes.length()
  self.scopes.push(new_scope_node(s, parent_s, [], [], []))
  s
}

///|
fn GraphBuilder::add_decl(
  self : GraphBuilder,
  s : Int,
  x : String,
  assoc_s : Int?,
) -> Unit {
  let d = self.decls.length()
  self.decls.push(new_decl_node(d, x, s, assoc_s))
  self.scopes[s].decl_ids.push(d)
}

///|
fn GraphBuilder::add_ref(
  self : GraphBuilder,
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
fn GraphBuilder::rqid(self : GraphBuilder, xs : @lm.LmQid, s : Int) -> Unit {
  match xs {
    @lm.LmQid::Single(x) => {
      self.add_ref(s, x, false)
      ()
    }
    @lm.LmQid::Select(x, xs1) => {
      self.add_ref(s, x, false)
      let s1 = self.add_scope()
      self.add_ref(s1, x, true)
      self.rqid(xs1, s1)
    }
  }
}

///|
fn GraphBuilder::iqid(self : GraphBuilder, xs : @lm.LmQid, s : Int) -> Unit {
  match xs {
    @lm.LmQid::Single(x) => {
      self.add_ref(s, x, true)
      ()
    }
    @lm.LmQid::Select(_, xs1) => self.iqid(xs1, s)
  }
}

///|
fn GraphBuilder::recb(
  self : GraphBuilder,
  bs : Array[@lm.LmBind],
  s : Int,
) -> Unit {
  bs.each(b => {
    self.add_decl(s, b.name, None)
    self.exp(b.expr, s)
  })
}

///|
fn GraphBuilder::parb(
  self : GraphBuilder,
  bs : Array[@lm.LmBind],
  s : Int,
  s1 : Int,
) -> Unit {
  bs.each(b => {
    self.add_decl(s1, b.name, None)
    self.exp(b.expr, s)
  })
}

///|
fn GraphBuilder::seqb(
  self : GraphBuilder,
  bs : Array[@lm.LmBind],
  s : Int,
) -> Int {
  bs.fold(init=s, (s1, b) => {
    self.exp(b.expr, s1)
    let s2 = self.add_scope(parent_s=s1)
    self.add_decl(s2, b.name, None)
    s2
  })
}

///|
fn GraphBuilder::exp(self : GraphBuilder, e : @lm.LmExp, s : Int) -> Unit {
  match e {
    @lm.LmExp::Name(xs) => self.rqid(xs, s)
    @lm.LmExp::Fun(x, e1) | @lm.LmExp::Fix(x, e1) => {
      let s1 = self.add_scope(parent_s=s)
      self.add_decl(s1, x, None)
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
fn GraphBuilder::dec(self : GraphBuilder, d : @lm.LmDecl, s : Int) -> Unit {
  match d {
    @lm.LmDecl::ModuleDecl(x, ds) => {
      let s1 = self.add_scope(parent_s=s)
      self.add_decl(s, x, Some(s1))
      self.recd(ds, s1)
    }
    @lm.LmDecl::ImportDecl(xs) => {
      self.rqid(xs, s)
      self.iqid(xs, s)
    }
    @lm.LmDecl::DefDecl(x, e) => {
      self.add_decl(s, x, None)
      self.exp(e, s)
    }
  }
}

///|
fn GraphBuilder::recd(
  self : GraphBuilder,
  ds : Array[@lm.LmDecl],
  s : Int,
) -> Unit {
  ds.each(d => self.dec(d, s))
}

///|
fn GraphBuilder::finish(self : GraphBuilder) -> ScopeGraph {
  new_scope_graph(self.scopes, self.decls, self.refs)
}

///|
fn ensure_valid_graph(graph : ScopeGraph) -> Unit raise ScopeGraphBuildError {
  graph.validate() catch {
    err => raise ScopeGraphBuildError::InvalidGraph(err)
  }
}

///|
fn GraphBuilder::prog(
  p : @lm.LmProgram,
) -> ScopeGraph raise ScopeGraphBuildError {
  let g = GraphBuilder::new()
  let s = g.add_scope()
  g.recd(p.decls, s)
  let graph = g.finish()
  ensure_valid_graph(graph)
  graph
}

///|
/// Build a scope graph from LM AST (M2 coverage).
pub fn build_scope_graph_from_lm(
  program : @lm.LmProgram,
) -> ScopeGraph raise ScopeGraphBuildError {
  GraphBuilder::prog(program)
}
