import FourPlayersThreeCatalogData
import FourPlayersThreeTraceData

/-! Replay of the four-player, three-resource certificate. -/

namespace Ponds.FourPlayersThree

open Certificates

private def fieldBase : ℕ := 16384

private def fields : ℕ → ℕ → List ℕ
  | 0, _ => []
  | count + 1, data => (data % fieldBase) :: fields count (data / fieldBase)

private def decodeStep (packed : ℕ) : TraceStep :=
  let isLogical := packed % fieldBase == 1
  let header := packed / fieldBase
  let clauseLength := header % fieldBase
  let hintHeader := header / fieldBase
  let hintLength := hintHeader % fieldBase
  let payload := fields (clauseLength + hintLength) (hintHeader / fieldBase)
  let clause := (payload.take clauseLength).map fun (code : ℕ) =>
    { atom := code / 2, positive := code % 2 == 0 : Lit }
  let hints := payload.drop clauseLength
  if isLogical then .logical clause hints else .arithmetic clause hints

def traceStepAt (index : ℕ) : Option TraceStep :=
  ((packedTracePart (index / 100))[index % 100]?).map decodeStep

def traceChecks : Bool :=
  match (List.range 9634).mapM traceStepAt with
  | none => false
  | some steps => refutationCheck arithmeticAtom atomForm initialClauses steps

def checkTraceArithmetic : Clause → List ℕ → Bool :=
  sparseArithmeticCheck arithmeticAtom atomForm atomSupport

def indexedCheck (index : ℕ) : Bool :=
  checkIndexedStep checkTraceArithmetic initialClauseAt 1443 traceStepAt index

def traceBlockCheck (block : ℕ) : Bool :=
  (List.range' (block * 100) (min 100 (9634 - block * 100))).all indexedCheck

theorem indexedCheck_of_block {i : ℕ} (hi : i < 9634)
    (h : traceBlockCheck (i / 100) = true) : indexedCheck i = true := by
  unfold traceBlockCheck at h
  apply List.all_eq_true.mp h i
  rw [List.mem_range'_1]
  constructor
  · omega
  · omega

end Ponds.FourPlayersThree
