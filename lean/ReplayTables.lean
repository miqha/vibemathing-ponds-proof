import Lean.Elab.Term
import Lean.Meta.AppBuilder

/-!
Pack 32 sparse clause masks or hint lists per block. The term elaborator
only constructs two Nat literals and a partial application of lookup.
The kernel still checks the resulting values with WideReplay.
-/

namespace Ponds.Certificates.ReplayTables

def lookup (width data i : Nat) : Nat :=
  Nat.land (Nat.shiftRight data (Nat.mul (Nat.land i 31) width))
    (Nat.sub (Nat.shiftLeft 1 width) 1)

open Lean Elab Term

private def parseBlock (s : String) (masks : Bool) : TermElabM Expr := do
  let lines := s.splitOn ","
  if lines.length > 32 then throwError "expected at most 32 entries"
  let mut width := 1
  let mut entries := #[]
  for line in lines do
    let fields := if line.isEmpty then [] else line.splitOn " "
    let mut value := 0
    for field in fields.reverse do
      let some x := field.toNat? | throwError "invalid field {field}"
      if masks then
        if x ≥ 65536 then throwError "literal out of range"
        value := value ||| (1 <<< x)
      else
        if x ≥ 2 ^ 36 then throwError "hint out of range"
        value := (value <<< 36) + x
    unless masks do
      if fields.length ≥ 256 then throwError "hint count out of range"
      value := (value <<< 8) + fields.length
    width := max width (value.log2 + 1)
    entries := entries.push value
  let data := entries.foldr (fun x acc => (acc <<< width) + x) 0
  return mkApp2 (mkConst ``lookup) (mkRawNatLit width) (mkRawNatLit data)

elab "clauseMasks% " s:str : term => parseBlock s.getString true
elab "proofHints% " s:str : term => parseBlock s.getString false

private def natList (s : String) : TermElabM Expr := do
  let xs ← (s.splitOn " ").mapM fun field => do
    let some x := field.toNat? | throwError "expected a natural number"
    pure (mkRawNatLit x)
  Meta.mkListLit (mkConst ``Nat) xs

/-- Each record contains literal codes followed by their Farkas multipliers.
The result is an ordinary array of pairs, read by the arithmetic checker. -/
elab "linearRows% " s:str : term => do
  let ty := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
  let pair := mkApp2 (mkConst ``Prod.mk [.zero, .zero]) ty ty
  let rows ← (s.getString.splitOn ",").mapM fun line => do
    let [codes, weights] := line.splitOn "/" | throwError "invalid arithmetic row"
    pure (mkApp2 pair (← natList codes) (← natList weights))
  Meta.mkArrayLit (mkApp2 (mkConst ``Prod [.zero, .zero]) ty ty) rows

end Ponds.Certificates.ReplayTables
