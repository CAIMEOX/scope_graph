///|
/// LM grammar model (paper Fig. 4): qualified identifier.
pub(all) enum LmQid {
  Single(String)
  Select(String, LmQid)
} derive(Eq, Show)

///|
/// Binding pair used by let/letrec/letpar.
pub(all) struct LmBind {
  name : String
  expr : LmExp
} derive(Eq, Show)

///|
/// LM expression model.
pub(all) enum LmExp {
  Name(LmQid)
  Fun(String, LmExp)
  Fix(String, LmExp)
  Let(Array[LmBind], LmExp)
  LetRec(Array[LmBind], LmExp)
  LetPar(Array[LmBind], LmExp)
  App(LmExp, LmExp)
  BinOp(LmExp, String, LmExp)
  IntLit(Int)
} derive(Eq, Show)

///|
/// LM declaration model.
pub(all) enum LmDecl {
  ModuleDecl(String, Array[LmDecl])
  ImportDecl(LmQid)
  DefDecl(String, LmExp)
} derive(Eq, Show)

///|
/// LM program root.
pub(all) struct LmProgram {
  decls : Array[LmDecl]
} derive(Eq, Show)

///|
pub fn qid_parts(qid : LmQid) -> Array[String] {
  match qid {
    Single(name) => [name]
    Select(head, tail) => [head].add(qid_parts(tail))
  }
}

///|
pub fn qid_from_parts(parts : Array[String]) -> LmQid? {
  fn build(parts : Array[String], idx : Int) -> LmQid {
    if idx + 1 >= parts.length() {
      Single(parts[idx])
    } else {
      Select(parts[idx], build(parts, idx + 1))
    }
  }

  guard !parts.is_empty() else { return None }
  Some(build(parts, 0))
}
