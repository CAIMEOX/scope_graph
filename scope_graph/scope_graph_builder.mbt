///|
/// Scope graph build errors.
pub(all) suberror ScopeGraphBuildError {
  InvalidGraph(ScopeGraphError)
} derive(Eq, Show)

///|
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
fn GraphBuilder::add_scope(self : GraphBuilder, parent : Int?) -> Int {
  let scope_id = self.scopes.length()
  self.scopes.push(new_scope_node(scope_id, parent, [], [], []))
  scope_id
}

///|
fn GraphBuilder::add_decl(
  self : GraphBuilder,
  scope_id : Int,
  name : String,
  assoc_scope_id : Int?,
) -> Int {
  let decl_id = self.decls.length()
  self.decls.push(new_decl_node(decl_id, name, scope_id, assoc_scope_id))
  self.scopes[scope_id].decl_ids.push(decl_id)
  decl_id
}

///|
fn GraphBuilder::add_ref(
  self : GraphBuilder,
  scope_id : Int,
  name : String,
  is_import : Bool,
) -> Int {
  let ref_id = self.refs.length()
  self.refs.push(new_ref_node(ref_id, name, scope_id, is_import))
  self.scopes[scope_id].ref_ids.push(ref_id)
  if is_import {
    self.scopes[scope_id].import_ref_ids.push(ref_id)
  }
  ref_id
}

///|
fn GraphBuilder::build_qid_r(
  self : GraphBuilder,
  qid : @lm.LmQid,
  scope_id : Int,
) -> Unit {
  match qid {
    @lm.LmQid::Single(name) => {
      ignore(self.add_ref(scope_id, name, false))
      ()
    }
    @lm.LmQid::Select(head, tail) => {
      ignore(self.add_ref(scope_id, head, false))
      let anon_scope_id = self.add_scope(None)
      ignore(self.add_ref(anon_scope_id, head, true))
      self.build_qid_r(tail, anon_scope_id)
    }
  }
}

///|
fn GraphBuilder::build_qid_i(
  self : GraphBuilder,
  qid : @lm.LmQid,
  scope_id : Int,
) -> Unit {
  match qid {
    @lm.LmQid::Single(name) => {
      ignore(self.add_ref(scope_id, name, true))
      ()
    }
    @lm.LmQid::Select(_, tail) => self.build_qid_i(tail, scope_id)
  }
}

///|
fn GraphBuilder::build_bindings_rec(
  self : GraphBuilder,
  binds : Array[@lm.LmBind],
  scope_id : Int,
) -> Unit {
  binds.each(bind => {
    ignore(self.add_decl(scope_id, bind.name, None))
    self.build_exp(bind.expr, scope_id)
  })
}

///|
fn GraphBuilder::build_bindings_par(
  self : GraphBuilder,
  binds : Array[@lm.LmBind],
  init_scope_id : Int,
  decl_scope_id : Int,
) -> Unit {
  binds.each(bind => {
    ignore(self.add_decl(decl_scope_id, bind.name, None))
    self.build_exp(bind.expr, init_scope_id)
  })
}

///|
fn GraphBuilder::build_bindings_seq(
  self : GraphBuilder,
  binds : Array[@lm.LmBind],
  start_scope_id : Int,
) -> Int {
  binds.fold(init=start_scope_id, (scope_id, bind) => {
    self.build_exp(bind.expr, scope_id)
    let next_scope_id = self.add_scope(Some(scope_id))
    ignore(self.add_decl(next_scope_id, bind.name, None))
    next_scope_id
  })
}

///|
fn GraphBuilder::build_exp(
  self : GraphBuilder,
  exp : @lm.LmExp,
  scope_id : Int,
) -> Unit {
  match exp {
    @lm.LmExp::Name(qid) => self.build_qid_r(qid, scope_id)
    @lm.LmExp::Fun(name, body) | @lm.LmExp::Fix(name, body) => {
      let inner_scope_id = self.add_scope(Some(scope_id))
      ignore(self.add_decl(inner_scope_id, name, None))
      self.build_exp(body, inner_scope_id)
    }
    @lm.LmExp::Let(binds, body) => {
      let body_scope_id = self.build_bindings_seq(binds, scope_id)
      self.build_exp(body, body_scope_id)
    }
    @lm.LmExp::LetRec(binds, body) => {
      let inner_scope_id = self.add_scope(Some(scope_id))
      self.build_bindings_rec(binds, inner_scope_id)
      self.build_exp(body, inner_scope_id)
    }
    @lm.LmExp::LetPar(binds, body) => {
      let inner_scope_id = self.add_scope(Some(scope_id))
      self.build_bindings_par(binds, scope_id, inner_scope_id)
      self.build_exp(body, inner_scope_id)
    }
    @lm.LmExp::App(lhs, rhs) => {
      self.build_exp(lhs, scope_id)
      self.build_exp(rhs, scope_id)
    }
    @lm.LmExp::BinOp(lhs, _, rhs) => {
      self.build_exp(lhs, scope_id)
      self.build_exp(rhs, scope_id)
    }
    @lm.LmExp::IntLit(_) => ()
  }
}

///|
fn GraphBuilder::build_decl(
  self : GraphBuilder,
  decl : @lm.LmDecl,
  scope_id : Int,
) -> Unit {
  match decl {
    @lm.LmDecl::ModuleDecl(name, decls) => {
      let inner_scope_id = self.add_scope(Some(scope_id))
      ignore(self.add_decl(scope_id, name, Some(inner_scope_id)))
      decls.each(decl => self.build_decl(decl, inner_scope_id))
    }
    @lm.LmDecl::ImportDecl(qid) => {
      self.build_qid_r(qid, scope_id)
      self.build_qid_i(qid, scope_id)
    }
    @lm.LmDecl::DefDecl(name, exp) => {
      ignore(self.add_decl(scope_id, name, None))
      self.build_exp(exp, scope_id)
    }
  }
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
/// Build a scope graph from LM AST (M2 coverage).
pub fn build_scope_graph_from_lm(
  program : @lm.LmProgram,
) -> ScopeGraph raise ScopeGraphBuildError {
  let builder = GraphBuilder::new()
  let root_scope_id = builder.add_scope(None)
  program.decls.each(decl => builder.build_decl(decl, root_scope_id))
  let graph = builder.finish()
  ensure_valid_graph(graph)
  graph
}
