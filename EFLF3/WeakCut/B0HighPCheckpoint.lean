module

public import EFLF3.WeakCut.B0ThreeRedTable
public import EFLF3.WeakCut.B0WWWSixMarks
public import EFLF3.WeakCut.B0WWWTwoFiveMarks

@[expose] public section
namespace EFLF3.WeakCut

/-- The remaining exact premises after proving all five p=6 or p=7 fields
at h≥5. No assertion of these four premises is made here. -/
structure B0AfterHighP : Prop where
  lowPHighH : ∀ (P : Pack) (c : Cut), P.r c = 0 → 5 ≤ P.h c →
    (P.p c ≤ 4 ∨ P.p c = 5 ∧ P.h c ≤ 7) → P.B0Target
  hFour : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.h c = 4 → P.B0Target
  pSevenLowH : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.p c = 7 → P.h c ≤ 3 → P.B0Target
  pFiveH8 : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.p c = 5 → P.h c = 8 → P.q c = 0 → P.B0Target

/-- Checked wiring of the completed fields into the existing case splitter.
This is conditional on the four fields of `B0AfterHighP`. -/
theorem B0AfterHighP.to_zeroToPositive (R : B0AfterHighP) :
    ∀ (P : Pack) (c : Cut), P.r c = 0 → P.B0Target :=
  B0AnalyticRemainder.to_zeroToPositive
    { lowPHighH := R.lowPHighH
      hFour := R.hFour
      pSevenLowH := R.pSevenLowH
      pFiveH8 := R.pFiveH8
      pSixH5 := fun P c hr hp hh _ => P.zeroToPositive_of_p_six_h_five c hr hp hh
      pSixH6 := fun P c hr hp hh _ => P.zeroToPositive_of_p_six_h_six c hr hp hh
      pSixH7 := fun P c hr hp hh _ => P.zeroToPositive_of_p_six_h_seven c hr hp hh
      pSevenH5 := fun P c hr hp hh _ => P.zeroToPositive_of_p_seven_h_five c hr hp hh
      pSevenH6 := fun P c hr hp hh _ => P.zeroToPositive_of_p_seven_h_six c hr hp hh }

#print axioms B0AfterHighP.to_zeroToPositive

end EFLF3.WeakCut
