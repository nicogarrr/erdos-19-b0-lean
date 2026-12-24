module
public import EFLF3.WeakCut.B0WWWSixCert0
public import EFLF3.WeakCut.B0WWWSixCert1
public import EFLF3.WeakCut.B0WWWSixCert2
public import EFLF3.WeakCut.B0WWWSixCert3
public import EFLF3.WeakCut.B0WWWSixCert4
public import EFLF3.WeakCut.B0WWWSixRowsCross
public import EFLF3.WeakCut.B0WWWSixRowsOutside
public import Mathlib.Tactic.FinCases
@[expose] public section
namespace EFLF3.WeakCut

theorem wwwSixAllTemplates (i : Fin 30) : WWWSixCertCheck i := by
  fin_cases i
  · exact wwwSixTemplate0
  · exact wwwSixTemplate1
  · exact wwwSixTemplate2
  · exact wwwSixTemplate3
  · exact wwwSixTemplate4
  · exact wwwSixTemplate5
  · exact wwwSixTemplate6
  · exact wwwSixTemplate7
  · exact wwwSixTemplate8
  · exact wwwSixTemplate9
  · exact wwwSixTemplate10
  · exact wwwSixTemplate11
  · exact wwwSixTemplate12
  · exact wwwSixTemplate13
  · exact wwwSixTemplate14
  · exact wwwSixTemplate15
  · exact wwwSixTemplate16
  · exact wwwSixTemplate17
  · exact wwwSixTemplate18
  · exact wwwSixTemplate19
  · exact wwwSixTemplate20
  · exact wwwSixTemplate21
  · exact wwwSixTemplate22
  · exact wwwSixTemplate23
  · exact wwwSixTemplate24
  · exact wwwSixTemplate25
  · exact wwwSixTemplate26
  · exact wwwSixTemplate27
  · exact wwwSixTemplate28
  · exact wwwSixTemplate29

theorem wwwSixAllRows (cross : Bool) (i : Fin 25) : ∀ j : Fin 25, i ≤ j →
    WWWAllowedEdge i ≠ WWWSixRoot cross → WWWAllowedEdge j ≠ WWWSixRoot cross →
      WWWSixRowValid cross i j := by
  cases cross
  · fin_cases i
    · exact wwwSixRootOutside0
    · exact wwwSixRootOutside1
    · exact wwwSixRootOutside2
    · exact wwwSixRootOutside3
    · exact wwwSixRootOutside4
    · exact wwwSixRootOutside5
    · exact wwwSixRootOutside6
    · exact wwwSixRootOutside7
    · exact wwwSixRootOutside8
    · exact wwwSixRootOutside9
    · exact wwwSixRootOutside10
    · exact wwwSixRootOutside11
    · exact wwwSixRootOutside12
    · exact wwwSixRootOutside13
    · exact wwwSixRootOutside14
    · exact wwwSixRootOutside15
    · exact wwwSixRootOutside16
    · exact wwwSixRootOutside17
    · exact wwwSixRootOutside18
    · exact wwwSixRootOutside19
    · exact wwwSixRootOutside20
    · exact wwwSixRootOutside21
    · exact wwwSixRootOutside22
    · exact wwwSixRootOutside23
    · exact wwwSixRootOutside24
  · fin_cases i
    · exact wwwSixRootCross0
    · exact wwwSixRootCross1
    · exact wwwSixRootCross2
    · exact wwwSixRootCross3
    · exact wwwSixRootCross4
    · exact wwwSixRootCross5
    · exact wwwSixRootCross6
    · exact wwwSixRootCross7
    · exact wwwSixRootCross8
    · exact wwwSixRootCross9
    · exact wwwSixRootCross10
    · exact wwwSixRootCross11
    · exact wwwSixRootCross12
    · exact wwwSixRootCross13
    · exact wwwSixRootCross14
    · exact wwwSixRootCross15
    · exact wwwSixRootCross16
    · exact wwwSixRootCross17
    · exact wwwSixRootCross18
    · exact wwwSixRootCross19
    · exact wwwSixRootCross20
    · exact wwwSixRootCross21
    · exact wwwSixRootCross22
    · exact wwwSixRootCross23
    · exact wwwSixRootCross24

#print axioms wwwSixAllTemplates
#print axioms wwwSixAllRows

end EFLF3.WeakCut
