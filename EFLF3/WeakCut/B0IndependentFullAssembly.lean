module
public import EFLF3.WeakCut.B0PFiveHEight
public import EFLF3.WeakCut.B0HFourPLeFive
@[expose] public section
namespace EFLF3.WeakCut

theorem Pack.zeroToPositive_independentB0 (P : Pack) (c : Cut) (hr : P.r c = 0) :
    ∃ d : Cut, P.r d = 1 ∨ P.r d = 2 :=
  B0AfterPSixSevenAndEight.to_zeroToPositive
    { lowPHighH := Pack.zeroToPositive_lowPHighH_B0
      hFourPLeFive := Pack.zeroToPositive_of_h_four_p_le_five } P c hr

#print axioms Pack.zeroToPositive_independentB0
end EFLF3.WeakCut
