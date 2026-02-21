///|
test "scope graph core: minimal graph is well-formed" {
  let graph = new_scope_graph(
    [new_scope_node(0, None, [0], [0], [])],
    [new_decl_node(0, "x", 0, None)],
    [new_ref_node(0, "x", 0, false)],
  )
  graph.validate()
  assert_eq(graph.is_well_formed(), true)
}

///|
test "scope graph core: import refs must be subset of refs" {
  let graph = new_scope_graph(
    [new_scope_node(0, None, [0], [], [0])],
    [new_decl_node(0, "m", 0, Some(0))],
    [new_ref_node(0, "m", 0, true)],
  )
  assert_eq(graph.is_well_formed(), false)
}

///|
test "scope graph core: declaration must appear in exactly one scope" {
  let graph = new_scope_graph(
    [
      new_scope_node(0, None, [0], [], []),
      new_scope_node(1, Some(0), [0], [], []),
    ],
    [new_decl_node(0, "x", 0, None)],
    [],
  )
  assert_eq(graph.is_well_formed(), false)
}

///|
test "scope graph core: parent relation must be well-founded" {
  let graph = new_scope_graph([new_scope_node(0, Some(0), [], [], [])], [], [])
  let result : Result[Unit, ScopeGraphError] = try? graph.validate()
  guard result is Err(_) else { fail("expected scope graph validation error") }
  assert_eq(graph.is_well_formed(), false)
}
