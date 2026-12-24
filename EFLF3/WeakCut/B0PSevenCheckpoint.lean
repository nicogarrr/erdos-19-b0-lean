module

public import EFLF3.WeakCut.B0FanoHFour

@[expose] public section
namespace EFLF3.WeakCut

/-- Entire p=7 B0 domain, with h≤6 forced by tally. -/
theorem Pack.zeroToPositive_of_p_seven (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 7) : P.B0Target := by
  have ht := P.tally c
  by_cases h₁ : P.h c ≤ 3
  · exact P.zeroToPositive_of_p_seven_h_le_three c hr hp h₁
  by_cases h₄ : P.h c = 4
  · exact P.zeroToPositive_of_p_seven_h_four c hr hp h₄
  by_cases h₅ : P.h c = 5
  · exact P.zeroToPositive_of_p_seven_h_five c hr hp h₅
  · exact P.zeroToPositive_of_p_seven_h_six c hr hp (by omega)

/-- The remaining exact B0 premises with all p=7 profiles discharged. -/
structure B0AfterPSeven : Prop where
  lowPHighH : ∀ (P : Pack) (c : Cut), P.r c = 0 → 5 ≤ P.h c →
    (P.p c ≤ 4 ∨ P.p c = 5 ∧ P.h c ≤ 7) → P.B0Target
  hFourPLeSix : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.h c = 4 → P.p c ≤ 6 → P.B0Target
  pFiveH8 : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.p c = 5 → P.h c = 8 → P.q c = 0 → P.B0Target

/-- Conditional assembler, not an assertion of the three remaining premises. -/
theorem B0AfterPSeven.to_zeroToPositive (R : B0AfterPSeven) :
    ∀ (P : Pack) (c : Cut), P.r c = 0 → P.B0Target :=
  B0AfterHighPAndLowH.to_zeroToPositive
    { lowPHighH := R.lowPHighH
      hFour := fun P c hr hh => by
        have hp := P.p_le_seven_for_B0 c
        by_cases h₇ : P.p c = 7
        · exact P.zeroToPositive_of_p_seven_h_four c hr h₇ hh
        · exact R.hFourPLeSix P c hr hh (by omega)
      pFiveH8 := R.pFiveH8 }

#print axioms Pack.zeroToPositive_of_p_seven
#print axioms B0AfterPSeven.to_zeroToPositive

end EFLF3.WeakCut
