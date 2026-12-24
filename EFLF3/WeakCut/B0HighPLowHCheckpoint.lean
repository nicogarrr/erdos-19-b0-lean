module

public import EFLF3.WeakCut.B0HighPCheckpoint
public import EFLF3.WeakCut.B0FanoHTwo

@[expose] public section
namespace EFLF3.WeakCut

/-- The three remaining exact premises after also discharging pSevenLowH. -/
structure B0AfterHighPAndLowH : Prop where
  lowPHighH : ∀ (P : Pack) (c : Cut), P.r c = 0 → 5 ≤ P.h c →
    (P.p c ≤ 4 ∨ P.p c = 5 ∧ P.h c ≤ 7) → P.B0Target
  hFour : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.h c = 4 → P.B0Target
  pFiveH8 : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.p c = 5 → P.h c = 8 → P.q c = 0 → P.B0Target

/-- Conditional assembler of the exact cut-only B0 bridge field. -/
theorem B0AfterHighPAndLowH.to_zeroToPositive (R : B0AfterHighPAndLowH) :
    ∀ (P : Pack) (c : Cut), P.r c = 0 → P.B0Target :=
  B0AfterHighP.to_zeroToPositive
    { lowPHighH := R.lowPHighH
      hFour := R.hFour
      pSevenLowH := fun P c hr hp hh => P.zeroToPositive_of_p_seven_h_le_three c hr hp hh
      pFiveH8 := R.pFiveH8 }

#print axioms B0AfterHighPAndLowH.to_zeroToPositive

end EFLF3.WeakCut
