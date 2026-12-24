module
public import EFLF3.WeakCut.B0WWWTwoCert0
public import EFLF3.WeakCut.B0WWWTwoCert1
public import EFLF3.WeakCut.B0WWWTwoCert2
public import EFLF3.WeakCut.B0WWWTwoCert3
public import EFLF3.WeakCut.B0WWWTwoCert4
public import EFLF3.WeakCut.B0WWWTwoCert5
public import EFLF3.WeakCut.B0WWWTwoCert6
public import EFLF3.WeakCut.B0WWWTwoRowsTouch
public import EFLF3.WeakCut.B0WWWTwoRowsDisjoint
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace EFLF3.WeakCut

theorem wwwTwoAllTemplates (i : Fin 39) : WWWTwoCertCheck i := by
  fin_cases i
  · exact wwwTwoTemplate0
  · exact wwwTwoTemplate1
  · exact wwwTwoTemplate2
  · exact wwwTwoTemplate3
  · exact wwwTwoTemplate4
  · exact wwwTwoTemplate5
  · exact wwwTwoTemplate6
  · exact wwwTwoTemplate7
  · exact wwwTwoTemplate8
  · exact wwwTwoTemplate9
  · exact wwwTwoTemplate10
  · exact wwwTwoTemplate11
  · exact wwwTwoTemplate12
  · exact wwwTwoTemplate13
  · exact wwwTwoTemplate14
  · exact wwwTwoTemplate15
  · exact wwwTwoTemplate16
  · exact wwwTwoTemplate17
  · exact wwwTwoTemplate18
  · exact wwwTwoTemplate19
  · exact wwwTwoTemplate20
  · exact wwwTwoTemplate21
  · exact wwwTwoTemplate22
  · exact wwwTwoTemplate23
  · exact wwwTwoTemplate24
  · exact wwwTwoTemplate25
  · exact wwwTwoTemplate26
  · exact wwwTwoTemplate27
  · exact wwwTwoTemplate28
  · exact wwwTwoTemplate29
  · exact wwwTwoTemplate30
  · exact wwwTwoTemplate31
  · exact wwwTwoTemplate32
  · exact wwwTwoTemplate33
  · exact wwwTwoTemplate34
  · exact wwwTwoTemplate35
  · exact wwwTwoTemplate36
  · exact wwwTwoTemplate37
  · exact wwwTwoTemplate38

theorem wwwTwoAllRows (touch : Bool) (i : Fin 22) : ∀ j : Fin 22, i ≤ j → WWWTwoRowValid touch i j := by
  cases touch
  · fin_cases i
    · exact wwwTwoRowDisjoint0
    · exact wwwTwoRowDisjoint1
    · exact wwwTwoRowDisjoint2
    · exact wwwTwoRowDisjoint3
    · exact wwwTwoRowDisjoint4
    · exact wwwTwoRowDisjoint5
    · exact wwwTwoRowDisjoint6
    · exact wwwTwoRowDisjoint7
    · exact wwwTwoRowDisjoint8
    · exact wwwTwoRowDisjoint9
    · exact wwwTwoRowDisjoint10
    · exact wwwTwoRowDisjoint11
    · exact wwwTwoRowDisjoint12
    · exact wwwTwoRowDisjoint13
    · exact wwwTwoRowDisjoint14
    · exact wwwTwoRowDisjoint15
    · exact wwwTwoRowDisjoint16
    · exact wwwTwoRowDisjoint17
    · exact wwwTwoRowDisjoint18
    · exact wwwTwoRowDisjoint19
    · exact wwwTwoRowDisjoint20
    · exact wwwTwoRowDisjoint21
  · fin_cases i
    · exact wwwTwoRowTouch0
    · exact wwwTwoRowTouch1
    · exact wwwTwoRowTouch2
    · exact wwwTwoRowTouch3
    · exact wwwTwoRowTouch4
    · exact wwwTwoRowTouch5
    · exact wwwTwoRowTouch6
    · exact wwwTwoRowTouch7
    · exact wwwTwoRowTouch8
    · exact wwwTwoRowTouch9
    · exact wwwTwoRowTouch10
    · exact wwwTwoRowTouch11
    · exact wwwTwoRowTouch12
    · exact wwwTwoRowTouch13
    · exact wwwTwoRowTouch14
    · exact wwwTwoRowTouch15
    · exact wwwTwoRowTouch16
    · exact wwwTwoRowTouch17
    · exact wwwTwoRowTouch18
    · exact wwwTwoRowTouch19
    · exact wwwTwoRowTouch20
    · exact wwwTwoRowTouch21

#print axioms wwwTwoAllTemplates
#print axioms wwwTwoAllRows

end EFLF3.WeakCut
