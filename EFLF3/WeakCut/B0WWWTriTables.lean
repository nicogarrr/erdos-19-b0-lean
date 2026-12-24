module
public import EFLF3.WeakCut.B0WWWTriCert0
public import EFLF3.WeakCut.B0WWWTriCert1
public import EFLF3.WeakCut.B0WWWTriCert2
public import EFLF3.WeakCut.B0WWWTriCert3
public import EFLF3.WeakCut.B0WWWTriCert4
public import EFLF3.WeakCut.B0WWWTriCert5
public import EFLF3.WeakCut.B0WWWTriCert6
public import EFLF3.WeakCut.B0WWWTriCert7
public import EFLF3.WeakCut.B0WWWTriCert8
public import EFLF3.WeakCut.B0WWWTriCert9
public import EFLF3.WeakCut.B0WWWTriCert10
public import EFLF3.WeakCut.B0WWWTriCert11
public import EFLF3.WeakCut.B0WWWTriCert12
public import EFLF3.WeakCut.B0WWWTriCert13
public import EFLF3.WeakCut.B0WWWTriRows0
public import EFLF3.WeakCut.B0WWWTriRows1
public import EFLF3.WeakCut.B0WWWTriRows2
public import EFLF3.WeakCut.B0WWWTriRows3
@[expose] public section
namespace EFLF3.WeakCut
open Finset

theorem wwwTriAllTemplates (i : Fin 107) : WWWTriCertCheck i := by
  fin_cases i
  · exact wwwTriTemplate0
  · exact wwwTriTemplate1
  · exact wwwTriTemplate2
  · exact wwwTriTemplate3
  · exact wwwTriTemplate4
  · exact wwwTriTemplate5
  · exact wwwTriTemplate6
  · exact wwwTriTemplate7
  · exact wwwTriTemplate8
  · exact wwwTriTemplate9
  · exact wwwTriTemplate10
  · exact wwwTriTemplate11
  · exact wwwTriTemplate12
  · exact wwwTriTemplate13
  · exact wwwTriTemplate14
  · exact wwwTriTemplate15
  · exact wwwTriTemplate16
  · exact wwwTriTemplate17
  · exact wwwTriTemplate18
  · exact wwwTriTemplate19
  · exact wwwTriTemplate20
  · exact wwwTriTemplate21
  · exact wwwTriTemplate22
  · exact wwwTriTemplate23
  · exact wwwTriTemplate24
  · exact wwwTriTemplate25
  · exact wwwTriTemplate26
  · exact wwwTriTemplate27
  · exact wwwTriTemplate28
  · exact wwwTriTemplate29
  · exact wwwTriTemplate30
  · exact wwwTriTemplate31
  · exact wwwTriTemplate32
  · exact wwwTriTemplate33
  · exact wwwTriTemplate34
  · exact wwwTriTemplate35
  · exact wwwTriTemplate36
  · exact wwwTriTemplate37
  · exact wwwTriTemplate38
  · exact wwwTriTemplate39
  · exact wwwTriTemplate40
  · exact wwwTriTemplate41
  · exact wwwTriTemplate42
  · exact wwwTriTemplate43
  · exact wwwTriTemplate44
  · exact wwwTriTemplate45
  · exact wwwTriTemplate46
  · exact wwwTriTemplate47
  · exact wwwTriTemplate48
  · exact wwwTriTemplate49
  · exact wwwTriTemplate50
  · exact wwwTriTemplate51
  · exact wwwTriTemplate52
  · exact wwwTriTemplate53
  · exact wwwTriTemplate54
  · exact wwwTriTemplate55
  · exact wwwTriTemplate56
  · exact wwwTriTemplate57
  · exact wwwTriTemplate58
  · exact wwwTriTemplate59
  · exact wwwTriTemplate60
  · exact wwwTriTemplate61
  · exact wwwTriTemplate62
  · exact wwwTriTemplate63
  · exact wwwTriTemplate64
  · exact wwwTriTemplate65
  · exact wwwTriTemplate66
  · exact wwwTriTemplate67
  · exact wwwTriTemplate68
  · exact wwwTriTemplate69
  · exact wwwTriTemplate70
  · exact wwwTriTemplate71
  · exact wwwTriTemplate72
  · exact wwwTriTemplate73
  · exact wwwTriTemplate74
  · exact wwwTriTemplate75
  · exact wwwTriTemplate76
  · exact wwwTriTemplate77
  · exact wwwTriTemplate78
  · exact wwwTriTemplate79
  · exact wwwTriTemplate80
  · exact wwwTriTemplate81
  · exact wwwTriTemplate82
  · exact wwwTriTemplate83
  · exact wwwTriTemplate84
  · exact wwwTriTemplate85
  · exact wwwTriTemplate86
  · exact wwwTriTemplate87
  · exact wwwTriTemplate88
  · exact wwwTriTemplate89
  · exact wwwTriTemplate90
  · exact wwwTriTemplate91
  · exact wwwTriTemplate92
  · exact wwwTriTemplate93
  · exact wwwTriTemplate94
  · exact wwwTriTemplate95
  · exact wwwTriTemplate96
  · exact wwwTriTemplate97
  · exact wwwTriTemplate98
  · exact wwwTriTemplate99
  · exact wwwTriTemplate100
  · exact wwwTriTemplate101
  · exact wwwTriTemplate102
  · exact wwwTriTemplate103
  · exact wwwTriTemplate104
  · exact wwwTriTemplate105
  · exact wwwTriTemplate106

theorem wwwTriAllRows0 (i j : Fin 19) (h : i ≤ j) : WWWTriRowValid 0 i j := by
  fin_cases i
  · exact wwwTriRow0_0 j h
  · exact wwwTriRow0_1 j h
  · exact wwwTriRow0_2 j h
  · exact wwwTriRow0_3 j h
  · exact wwwTriRow0_4 j h
  · exact wwwTriRow0_5 j h
  · exact wwwTriRow0_6 j h
  · exact wwwTriRow0_7 j h
  · exact wwwTriRow0_8 j h
  · exact wwwTriRow0_9 j h
  · exact wwwTriRow0_10 j h
  · exact wwwTriRow0_11 j h
  · exact wwwTriRow0_12 j h
  · exact wwwTriRow0_13 j h
  · exact wwwTriRow0_14 j h
  · exact wwwTriRow0_15 j h
  · exact wwwTriRow0_16 j h
  · exact wwwTriRow0_17 j h
  · exact wwwTriRow0_18 j h

theorem wwwTriAllRows1 (i j : Fin 19) (h : i ≤ j) : WWWTriRowValid 1 i j := by
  fin_cases i
  · exact wwwTriRow1_0 j h
  · exact wwwTriRow1_1 j h
  · exact wwwTriRow1_2 j h
  · exact wwwTriRow1_3 j h
  · exact wwwTriRow1_4 j h
  · exact wwwTriRow1_5 j h
  · exact wwwTriRow1_6 j h
  · exact wwwTriRow1_7 j h
  · exact wwwTriRow1_8 j h
  · exact wwwTriRow1_9 j h
  · exact wwwTriRow1_10 j h
  · exact wwwTriRow1_11 j h
  · exact wwwTriRow1_12 j h
  · exact wwwTriRow1_13 j h
  · exact wwwTriRow1_14 j h
  · exact wwwTriRow1_15 j h
  · exact wwwTriRow1_16 j h
  · exact wwwTriRow1_17 j h
  · exact wwwTriRow1_18 j h

theorem wwwTriAllRows2 (i j : Fin 19) (h : i ≤ j) : WWWTriRowValid 2 i j := by
  fin_cases i
  · exact wwwTriRow2_0 j h
  · exact wwwTriRow2_1 j h
  · exact wwwTriRow2_2 j h
  · exact wwwTriRow2_3 j h
  · exact wwwTriRow2_4 j h
  · exact wwwTriRow2_5 j h
  · exact wwwTriRow2_6 j h
  · exact wwwTriRow2_7 j h
  · exact wwwTriRow2_8 j h
  · exact wwwTriRow2_9 j h
  · exact wwwTriRow2_10 j h
  · exact wwwTriRow2_11 j h
  · exact wwwTriRow2_12 j h
  · exact wwwTriRow2_13 j h
  · exact wwwTriRow2_14 j h
  · exact wwwTriRow2_15 j h
  · exact wwwTriRow2_16 j h
  · exact wwwTriRow2_17 j h
  · exact wwwTriRow2_18 j h

theorem wwwTriAllRows3 (i j : Fin 19) (h : i ≤ j) : WWWTriRowValid 3 i j := by
  fin_cases i
  · exact wwwTriRow3_0 j h
  · exact wwwTriRow3_1 j h
  · exact wwwTriRow3_2 j h
  · exact wwwTriRow3_3 j h
  · exact wwwTriRow3_4 j h
  · exact wwwTriRow3_5 j h
  · exact wwwTriRow3_6 j h
  · exact wwwTriRow3_7 j h
  · exact wwwTriRow3_8 j h
  · exact wwwTriRow3_9 j h
  · exact wwwTriRow3_10 j h
  · exact wwwTriRow3_11 j h
  · exact wwwTriRow3_12 j h
  · exact wwwTriRow3_13 j h
  · exact wwwTriRow3_14 j h
  · exact wwwTriRow3_15 j h
  · exact wwwTriRow3_16 j h
  · exact wwwTriRow3_17 j h
  · exact wwwTriRow3_18 j h

theorem wwwTriAllRows (s : Fin 4) (i j : Fin 19) (h : i ≤ j) : WWWTriRowValid s i j := by
  fin_cases s
  · exact wwwTriAllRows0 i j h
  · exact wwwTriAllRows1 i j h
  · exact wwwTriAllRows2 i j h
  · exact wwwTriAllRows3 i j h

theorem wwwTriZero (s : Fin 4) : ∃ C cap, B0WeightedCert univ (WWWTriStd s) ∅ C 4 cap := by
  fin_cases s
  · exact ⟨_,_,wwwTriTemplate0.toWeighted⟩
  · exact ⟨_,_,wwwTriTemplate17.toWeighted⟩
  · exact ⟨_,_,wwwTriTemplate60.toWeighted⟩
  · exact ⟨_,_,wwwTriTemplate75.toWeighted⟩

end EFLF3.WeakCut
