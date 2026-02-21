///|
/// Public builder entry for current implementation stage.
pub fn build_scope_graph(
  program : @lm.LmProgram,
) -> ScopeGraph raise ScopeGraphBuildError {
  build_scope_graph_from_lm(program)
}
