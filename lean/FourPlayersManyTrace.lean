import AffineCertificates
import FourPlayersManyCatalogData
import FourPlayersManyTraceData

namespace Ponds.FourPlayersSystem

open Certificates

private def fieldBase : ℕ := 32768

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

def fourFourStepAt (index : ℕ) : Option TraceStep :=
  ((packedTracePart (index / 100))[index % 100]?).map decodeStep

def fourFourArithmeticAtom (id : ℕ) : Bool :=
  decide (0 < id ∧ id ≤ 819)

def checkFourFourArithmetic : Clause → List ℕ → Bool :=
  affineArithmeticCheck 0 fourFourArithmeticAtom fourFourForm fourFourSupport

def checkFourFourStep (index : ℕ) : Bool :=
  checkIndexedStep checkFourFourArithmetic fourFourInputAt 601 fourFourStepAt index

def checkFourFourReplayBlock (block : ℕ) : Bool :=
  (List.range' (block * 100) (min 100 (fourFourStepCount - block * 100))).all checkFourFourStep

theorem checkFourFourStep_of_block {i : ℕ} (hi : i < fourFourStepCount)
    (h : checkFourFourReplayBlock (i / 100) = true) : checkFourFourStep i = true := by
  unfold checkFourFourReplayBlock at h
  apply List.all_eq_true.mp h i
  rw [List.mem_range'_1]
  constructor <;> omega

end Ponds.FourPlayersSystem
