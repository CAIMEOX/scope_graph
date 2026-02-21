///|
fn make_program(decls : Array[@lm.LmDecl]) -> @lm.LmProgram {
  @lm.LmProgram::{ decls, }
}

///|
fn int_set(xs : Array[Int]) -> @ihashset.HashSet[Int] {
  @ihashset.from_array(xs)
}

///|
test "M2 builder: def and simple ref" {
  let program = make_program([
    @lm.LmDecl::DefDecl("x", @lm.LmExp::IntLit(1)),
    @lm.LmDecl::DefDecl("y", @lm.LmExp::Name(@lm.LmQid::Single("x"))),
  ])

  let graph = build_scope_graph(program)
  assert_eq(graph.scope_count(), 1)
  assert_eq(graph.decl_count(), 2)
  assert_eq(graph.ref_count(), 1)
  assert_eq(graph.is_well_formed(), true)

  let root = graph.scopes[0]
  assert_eq(root.decl_ids, [0, 1])
  assert_eq(root.ref_ids, [0])
  assert_eq(root.import_ref_ids, [])
  assert_eq(graph.refs[0].name, "x")
  assert_eq(graph.refs[0].is_import, false)
}

///|
test "M2 builder: module and import" {
  let program = make_program([
    @lm.LmDecl::ModuleDecl("A", [@lm.LmDecl::DefDecl("x", @lm.LmExp::IntLit(1))]),
    @lm.LmDecl::ImportDecl(@lm.LmQid::Single("A")),
    @lm.LmDecl::DefDecl("y", @lm.LmExp::Name(@lm.LmQid::Single("x"))),
  ])

  let graph = build_scope_graph(program)
  assert_eq(graph.scope_count(), 2)
  assert_eq(graph.decl_count(), 3)
  assert_eq(graph.ref_count(), 3)
  assert_eq(graph.is_well_formed(), true)

  let root = graph.scopes[0]
  let module_scope = graph.scopes[1]

  assert_eq(root.decl_ids, [0, 2])
  assert_eq(root.ref_ids, [0, 1, 2])
  assert_eq(root.import_ref_ids, [1])
  assert_eq(module_scope.parent, Some(0))
  assert_eq(module_scope.decl_ids, [1])

  assert_eq(graph.decls[0].name, "A")
  assert_eq(graph.decls[0].assoc_scope_id, Some(1))
  assert_eq(graph.refs[0].name, "A")
  assert_eq(graph.refs[0].is_import, false)
  assert_eq(graph.refs[1].name, "A")
  assert_eq(graph.refs[1].is_import, true)
  assert_eq(graph.refs[2].name, "x")
  assert_eq(graph.refs[2].is_import, false)
}

///|
test "M2 builder: qualified import emits rqid + iqid pattern" {
  let program = make_program([
    @lm.LmDecl::ImportDecl(@lm.LmQid::Select("A", @lm.LmQid::Single("x"))),
  ])
  let graph = build_scope_graph(program)
  assert_eq(graph.scope_count(), 2)
  assert_eq(graph.decl_count(), 0)
  assert_eq(graph.ref_count(), 4)
  assert_eq(graph.is_well_formed(), true)

  let root = graph.scopes[0]
  let anon = graph.scopes[1]
  assert_eq(root.parent, None)
  assert_eq(root.ref_ids, [0, 3])
  assert_eq(root.import_ref_ids, [3])
  assert_eq(anon.parent, None)
  assert_eq(anon.ref_ids, [1, 2])
  assert_eq(anon.import_ref_ids, [1])

  assert_eq(graph.refs[0].name, "A")
  assert_eq(graph.refs[0].is_import, false)
  assert_eq(graph.refs[1].name, "A")
  assert_eq(graph.refs[1].is_import, true)
  assert_eq(graph.refs[2].name, "x")
  assert_eq(graph.refs[2].is_import, false)
  assert_eq(graph.refs[3].name, "x")
  assert_eq(graph.refs[3].is_import, true)
}

///|
test "M2 builder: let variants create expected scopes" {
  let let_program = make_program([
    @lm.LmDecl::DefDecl(
      "r",
      @lm.LmExp::Let(
        [
          @lm.LmBind::{ name: "x", expr: @lm.LmExp::IntLit(1) },
          @lm.LmBind::{
            name: "y",
            expr: @lm.LmExp::Name(@lm.LmQid::Single("x")),
          },
        ],
        @lm.LmExp::Name(@lm.LmQid::Single("y")),
      ),
    ),
  ])
  let let_graph = build_scope_graph(let_program)
  assert_eq(let_graph.scope_count(), 3)
  assert_eq(let_graph.decl_count(), 3)
  assert_eq(let_graph.ref_count(), 2)
  assert_eq(let_graph.scopes[0].decl_ids, [0])
  assert_eq(let_graph.scopes[1].decl_ids, [1])
  assert_eq(let_graph.scopes[2].decl_ids, [2])

  let letrec_program = make_program([
    @lm.LmDecl::DefDecl(
      "r",
      @lm.LmExp::LetRec(
        [
          @lm.LmBind::{
            name: "x",
            expr: @lm.LmExp::Name(@lm.LmQid::Single("y")),
          },
          @lm.LmBind::{
            name: "y",
            expr: @lm.LmExp::Name(@lm.LmQid::Single("x")),
          },
        ],
        @lm.LmExp::Name(@lm.LmQid::Single("x")),
      ),
    ),
  ])
  let letrec_graph = build_scope_graph(letrec_program)
  assert_eq(letrec_graph.scope_count(), 2)
  assert_eq(letrec_graph.decl_count(), 3)
  assert_eq(letrec_graph.ref_count(), 3)
  assert_eq(letrec_graph.scopes[1].decl_ids, [1, 2])
  assert_eq(letrec_graph.scopes[1].ref_ids, [0, 1, 2])

  let letpar_program = make_program([
    @lm.LmDecl::DefDecl(
      "r",
      @lm.LmExp::LetPar(
        [
          @lm.LmBind::{
            name: "x",
            expr: @lm.LmExp::Name(@lm.LmQid::Single("y")),
          },
          @lm.LmBind::{
            name: "y",
            expr: @lm.LmExp::Name(@lm.LmQid::Single("x")),
          },
        ],
        @lm.LmExp::Name(@lm.LmQid::Single("x")),
      ),
    ),
  ])
  let letpar_graph = build_scope_graph(letpar_program)
  assert_eq(letpar_graph.scope_count(), 2)
  assert_eq(letpar_graph.decl_count(), 3)
  assert_eq(letpar_graph.ref_count(), 3)
  assert_eq(letpar_graph.scopes[1].decl_ids, [1, 2])
  assert_eq(letpar_graph.scopes[0].ref_ids, [0, 1])
  assert_eq(letpar_graph.scopes[1].ref_ids, [2])
}

///|
test "M2 builder: fun and fix allocate inner scopes" {
  let program = make_program([
    @lm.LmDecl::DefDecl(
      "r",
      @lm.LmExp::App(
        @lm.LmExp::Fun("x", @lm.LmExp::Name(@lm.LmQid::Single("x"))),
        @lm.LmExp::Fix("y", @lm.LmExp::Name(@lm.LmQid::Single("y"))),
      ),
    ),
  ])
  let graph = build_scope_graph(program)
  assert_eq(graph.scope_count(), 3)
  assert_eq(graph.decl_count(), 3)
  assert_eq(graph.ref_count(), 2)
  assert_eq(graph.scopes[1].decl_ids, [1])
  assert_eq(graph.scopes[2].decl_ids, [2])
  assert_eq(graph.refs[0].name, "x")
  assert_eq(graph.refs[1].name, "y")
}

///|
test "M3 resolver: lexical shadowing" {
  let program = make_program([
    @lm.LmDecl::DefDecl("x", @lm.LmExp::IntLit(1)),
    @lm.LmDecl::DefDecl(
      "r",
      @lm.LmExp::Let(
        [@lm.LmBind::{ name: "x", expr: @lm.LmExp::IntLit(2) }],
        @lm.LmExp::Name(@lm.LmQid::Single("x")),
      ),
    ),
  ])
  let graph = build_scope_graph(program)
  let resolved = graph.resolve_ref(0)
  assert_eq(resolved, int_set([2]))
}

///|
test "M3 resolver: local beats import (D < I)" {
  let program = make_program([
    @lm.LmDecl::DefDecl("a", @lm.LmExp::IntLit(0)),
    @lm.LmDecl::ModuleDecl("M", [@lm.LmDecl::DefDecl("a", @lm.LmExp::IntLit(1))]),
    @lm.LmDecl::ImportDecl(@lm.LmQid::Single("M")),
    @lm.LmDecl::DefDecl("b", @lm.LmExp::Name(@lm.LmQid::Single("a"))),
  ])
  let graph = build_scope_graph(program)
  let resolved = graph.resolve_ref(2)
  assert_eq(resolved, int_set([0]))
}

///|
test "M3 resolver: import beats parent (I < P)" {
  let program = make_program([
    @lm.LmDecl::DefDecl("a", @lm.LmExp::IntLit(0)),
    @lm.LmDecl::ModuleDecl("M", [@lm.LmDecl::DefDecl("a", @lm.LmExp::IntLit(1))]),
    @lm.LmDecl::ModuleDecl("C", [
      @lm.LmDecl::ImportDecl(@lm.LmQid::Single("M")),
      @lm.LmDecl::DefDecl("b", @lm.LmExp::Name(@lm.LmQid::Single("a"))),
    ]),
  ])
  let graph = build_scope_graph(program)
  let resolved = graph.resolve_ref(2)
  assert_eq(resolved, int_set([2]))
}

///|
test "M3 resolver: no parent step after import (WF = P* I*)" {
  let graph = new_scope_graph(
    [
      new_scope_node(0, None, [0], [], []),
      new_scope_node(1, Some(2), [], [], []),
      new_scope_node(2, Some(0), [1], [], []),
      new_scope_node(3, Some(0), [], [0, 1], [0]),
    ],
    [new_decl_node(0, "M", 0, Some(1)), new_decl_node(1, "a", 2, None)],
    [new_ref_node(0, "M", 3, true), new_ref_node(1, "a", 3, false)],
  )
  let resolved = graph.resolve_ref(1)
  assert_eq(resolved, int_set([]))
}

///|
test "M3 resolver: seen-import handles cyclic imports" {
  let graph = new_scope_graph(
    [
      new_scope_node(0, None, [0, 1], [], []),
      new_scope_node(1, Some(0), [], [0], [0]),
      new_scope_node(2, Some(0), [], [1, 2], [1]),
    ],
    [new_decl_node(0, "A", 0, Some(1)), new_decl_node(1, "B", 0, Some(2))],
    [
      new_ref_node(0, "B", 1, true),
      new_ref_node(1, "A", 2, true),
      new_ref_node(2, "x", 2, false),
    ],
  )
  let resolved = graph.resolve_ref(2)
  assert_eq(resolved, int_set([]))
  let summary = graph.summarize()
  assert_eq(summary.unresolved_refs >= 1, true)
}
