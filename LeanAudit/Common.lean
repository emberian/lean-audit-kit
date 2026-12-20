import Lean

open Lean

namespace LeanAudit

inductive Severity where
  | P0 | P1 | P2 | INFO
  deriving Inhabited, BEq, Ord, Repr

instance : ToString Severity where
  toString | .P0 => "P0" | .P1 => "P1" | .P2 => "P2" | .INFO => "INFO"
instance : ToJson Severity := ⟨fun s => toJson (toString s)⟩

structure Finding where
  severity : Severity
  rule : String
  decl : Name
  detail : String
  deriving Inhabited, BEq, ToJson

instance : ToString Finding where
  toString f := s!"{f.severity} [{f.rule}] {f.decl}  {f.detail}"

abbrev Findings := Array Finding

def rank (fs : Findings) : Findings :=
  fs.qsort fun a b =>
    if a.severity == b.severity then toString a < toString b else compare a.severity b.severity == .lt

def render (fs : Findings) : String :=
  String.intercalate "\n" ((rank fs).toList.map toString)

end LeanAudit
