module
public import EFLF3.WeakCut.B0H8RedData
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace EFLF3.WeakCut
open Finset
set_option maxRecDepth 8192

set_option maxHeartbeats 1500000

def B0H8Cert (s : Fin 20) : Prop :=
  s ≠ B0H8Empty → s ≠ B0H8Triangle →
  let R := B0H8Red s
  let C := B0H8Cuts s
  let m := B0H8Cap s
  (∀ U ∈ C, U.card = 4 ∧ 0 < B0ForcedCost ∅ R U ∧ B0ForcedCost ∅ R U ≤ 2) ∧
  (∀ e ∈ B0H8Edges, e ∉ R → (C.filter (e ⊆ ·)).card ≤ m) ∧
  (8-R.card) * m < ∑ U ∈ C, (3 - B0ForcedCost ∅ R U)

instance (s : Fin 20) : Decidable (B0H8Cert s) := by unfold B0H8Cert; infer_instance

theorem b0H8Cert0 : B0H8Cert 0 := by decide
theorem b0H8Cert1 : B0H8Cert 1 := by decide
theorem b0H8Cert2 : B0H8Cert 2 := by decide
theorem b0H8Cert3 : B0H8Cert 3 := by decide
theorem b0H8Cert4 : B0H8Cert 4 := by decide
theorem b0H8Cert5 : B0H8Cert 5 := by decide
theorem b0H8Cert6 : B0H8Cert 6 := by decide
theorem b0H8Cert7 : B0H8Cert 7 := by decide
theorem b0H8Cert8 : B0H8Cert 8 := by decide
theorem b0H8Cert9 : B0H8Cert 9 := by decide
theorem b0H8Cert10 : B0H8Cert 10 := by decide
theorem b0H8Cert11 : B0H8Cert 11 := by decide
theorem b0H8Cert12 : B0H8Cert 12 := by decide
theorem b0H8Cert13 : B0H8Cert 13 := by decide
theorem b0H8Cert14 : B0H8Cert 14 := by decide
theorem b0H8Cert15 : B0H8Cert 15 := by decide
theorem b0H8Cert16 : B0H8Cert 16 := by decide
theorem b0H8Cert17 : B0H8Cert 17 := by decide
theorem b0H8Cert18 : B0H8Cert 18 := by decide
theorem b0H8Cert19 : B0H8Cert 19 := by decide

theorem b0H8AllCerts (s : Fin 20) : B0H8Cert s := by
  fin_cases s
  · exact b0H8Cert0
  · exact b0H8Cert1
  · exact b0H8Cert2
  · exact b0H8Cert3
  · exact b0H8Cert4
  · exact b0H8Cert5
  · exact b0H8Cert6
  · exact b0H8Cert7
  · exact b0H8Cert8
  · exact b0H8Cert9
  · exact b0H8Cert10
  · exact b0H8Cert11
  · exact b0H8Cert12
  · exact b0H8Cert13
  · exact b0H8Cert14
  · exact b0H8Cert15
  · exact b0H8Cert16
  · exact b0H8Cert17
  · exact b0H8Cert18
  · exact b0H8Cert19

end EFLF3.WeakCut
