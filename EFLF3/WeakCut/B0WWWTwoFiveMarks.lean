module

public import EFLF3.WeakCut.B0WWWTwoTables

@[expose] public section
namespace EFLF3.WeakCut
open Finset

private theorem WWWTwoCertOfRow {touch : Bool} {i j : Fin 22} (h : WWWTwoRowValid touch i j) :
    ∃ C, B0WeightedCert univ (B0StdTwoWWW touch)
      {WWWTwoAllowedEdge touch i,WWWTwoAllowedEdge touch j} C
      (5 - ({WWWTwoAllowedEdge touch i,WWWTwoAllowedEdge touch j} : B0SmallFamily).card) 1 := by
  let k := WWWTwoLookup touch i j
  let p := WWWTwoPerm k
  let F := (Finset.mapEmbedding p.toEmbedding).toEmbedding
  let d := WWWTwoTemplate (WWWTwoIndex k)
  have hRed : d.red.map F = {WWWTwoAllowedEdge touch i,WWWTwoAllowedEdge touch j} := h.2
  have hWWW : (B0StdTwoWWW d.touch).map F = B0StdTwoWWW touch := h.1
  have hW : (univ : B0SmallSet).map p.toEmbedding = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_map]
  have hc : d.red.card = ({WWWTwoAllowedEdge touch i,WWWTwoAllowedEdge touch j} : B0SmallFamily).card := by
    rw [← hRed,card_map]
  have hC : B0WeightedCert (univ : B0SmallSet) (B0StdTwoWWW d.touch) d.red d.cuts (5-d.red.card) 1 :=
    (wwwTwoAllTemplates (WWWTwoIndex k)).toWeighted
  have hMapped := hC.map p.toEmbedding
  change B0WeightedCert ((univ : B0SmallSet).map p.toEmbedding) ((B0StdTwoWWW d.touch).map F)
    (d.red.map F) (d.cuts.map F) (5-d.red.card) 1 at hMapped
  rw [hW,hWWW,hRed,hc] at hMapped
  exact ⟨_,hMapped⟩

/-- All sets of at most two allowed red pairs around either labeled WWW
shape have a weighted four-set certificate. -/
theorem WWWTwo_cert_labeled_five_marks {R : B0SmallFamily} {touch : Bool}
    (hAllowed : R ⊆ WWWTwoAllowedEdges touch) (hR : R.card ≤ 2) :
    ∃ C, B0WeightedCert univ (B0StdTwoWWW touch) R C (5-R.card) 1 := by
  classical
  have produce {f g : B0SmallSet} (hf : f ∈ R) (hg : g ∈ R)
      (hR : ({f,g} : B0SmallFamily) = R) :
      ∃ C, B0WeightedCert univ (B0StdTwoWWW touch) R C (5-R.card) 1 := by
    have hf' := hAllowed hf
    have hg' := hAllowed hg
    rw [← WWWTwoAllowedEdge_surj] at hf' hg'
    obtain ⟨i,_,hI⟩ := mem_image.mp hf'
    obtain ⟨j,_,hJ⟩ := mem_image.mp hg'
    rcases le_total i j with H | H
    · have hCert := WWWTwoCertOfRow (wwwTwoAllRows touch i j H)
      rwa [hI,hJ,hR] at hCert
    · have hCert := WWWTwoCertOfRow (wwwTwoAllRows touch j i H)
      rwa [hI,hJ,pair_comm g f,hR] at hCert
  by_cases h0 : R.card = 0
  · rw [card_eq_zero.mp h0]
    cases touch
    · exact ⟨_,wwwTwoTemplate0.toWeighted⟩
    · exact ⟨_,wwwTwoTemplate15.toWeighted⟩
  by_cases h1 : R.card = 1
  · obtain ⟨f,hf⟩ := card_eq_one.mp h1
    have hfm : f ∈ R := hf.symm ▸ mem_singleton_self f
    exact produce hfm hfm (by simpa using hf.symm)
  · obtain ⟨f,g,_,hfg⟩ := card_eq_two.mp (show R.card = 2 by omega)
    have hfm : f ∈ R := hfg.symm ▸ mem_insert_self _ _
    have hgm : g ∈ R := hfg.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    exact produce hfm hgm hfg.symm

/-- Weighted exit for five marks around two old WWW triples with at most
one point in common, with no assumption on how the marks were found. -/
theorem WWWTwo_five_marks_le_two_red {W T V : Finset Point} {R B : Finset (Finset Point)}
    (hW : W.card = 8) (hT : T ⊆ W) (hV : V ⊆ W) (hT3 : T.card = 3) (hV3 : V.card = 3)
    (hLin : (T ∩ V).card ≤ 1) (hR : R ⊆ W.powersetCard 2) (hB : B ⊆ W.powersetCard 2)
    (hRB : Disjoint R B) (hTot : R.card + B.card = 5) (hRc : R.card ≤ 2)
    (hRavoid : ∀ e ∈ R, ∀ t ∈ ({T,V} : Finset (Finset Point)), ¬ e ⊆ t)
    (hBavoid : ∀ e ∈ B, ∀ t ∈ ({T,V} : Finset (Finset Point)), ¬ e ⊆ t) :
    ∃ U ∈ W.powersetCard 4,
      B0ForcedCost {T,V} R U + (B.filter (· ⊆ U)).card = 1 ∨
      B0ForcedCost {T,V} R U + (B.filter (· ⊆ U)).card = 2 := by
  classical
  obtain ⟨i,touch,hi,hWWW⟩ := B0_label_two_WWW hW hT hV hT3 hV3 hLin
  let F := (Finset.mapEmbedding i).toEmbedding
  let R₀ := ((univ : B0SmallSet).powersetCard 2).filter (fun g => F g ∈ R)
  have hP : W.powersetCard 2 = ((univ : B0SmallSet).powersetCard 2).map F := by
    rw [← hi,powersetCard_map]
  have hMap : R₀.map F = R := by
    ext g
    simp only [R₀,mem_map,mem_filter]
    constructor
    · rintro ⟨a,⟨_,ha⟩,rfl⟩
      exact ha
    · intro hg
      have hgP := hR hg
      rw [hP] at hgP
      obtain ⟨a,ha,rfl⟩ := mem_map.mp hgP
      exact ⟨a,⟨ha,hg⟩,rfl⟩
  have hCard : R₀.card = R.card := by rw [← hMap,card_map]
  have hAllowed : R₀ ⊆ WWWTwoAllowedEdges touch := by
    intro f hf
    obtain ⟨hp,hm⟩ := mem_filter.mp hf
    rw [WWWTwoAllowedEdges_eq]
    refine mem_filter.mpr ⟨hp,fun t ht hsub => ?_⟩
    have hmem : F t ∈ ({T,V} : Finset (Finset Point)) := hWWW ▸ mem_map.mpr ⟨t,ht,rfl⟩
    exact hRavoid (F f) hm (F t) hmem (map_subset_map.mpr hsub)
  obtain ⟨C,hC⟩ := WWWTwo_cert_labeled_five_marks hAllowed (by omega)
  have hC' := hC.map i
  change B0WeightedCert ((univ : B0SmallSet).map i) ((B0StdTwoWWW touch).map F)
    (R₀.map F) (C.map F) (5-R₀.card) 1 at hC'
  rw [hi,hWWW,hMap,hCard] at hC'
  exact hC'.witness hB (by omega) hRB hBavoid

/-- Exact (6,5,2) B0 field. The two WWW triples and their compatibility
follow from tally and pair-linearity. -/
theorem Pack.zeroToPositive_of_p_six_h_five (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 6) (hh : P.h c = 5) : P.B0Target := by
  classical
  have ht := P.tally c
  have hq : (P.byACard c 0).card = 2 := show P.q c = 2 by omega
  obtain ⟨T,V,hTV,hWWW⟩ := card_eq_two.mp hq
  have hT : T ∈ P.byACard c 0 := hWWW.symm ▸ mem_insert_self _ _
  have hV : V ∈ P.byACard c 0 := hWWW.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hT' := (mem_filter.mp hT).1
  have hV' := (mem_filter.mp hV).1
  have hLin : (T ∩ V).card ≤ 1 := P.linear ⟨T,hT'⟩ ⟨V,hV'⟩ (fun H => hTV (congrArg Subtype.val H))
  obtain ⟨S,hS,hSc⟩ := P.exists_retainAAA_le_marks c (t := 2) (by omega)
  obtain ⟨hR,hB,hRB,hRc,hTot⟩ := P.markGraphs_spec c S
  have hAvoid (e : Finset Point) (he : e ∈ P.markRed c S ∪ P.markBlue c S)
      (t : Finset Point) (ht' : t ∈ ({T,V} : Finset (Finset Point))) : ¬ e ⊆ t :=
    P.markGraphs_avoidWWW c S (hWWW.symm ▸ ht') e he
  obtain ⟨U,hU,hCost⟩ := WWWTwo_five_marks_le_two_red c.card_W (P.WWW_subset_W c hT) (P.WWW_subset_W c hV)
    (P.card_each ⟨T,hT'⟩) (P.card_each ⟨V,hV'⟩) hLin hR hB hRB (hTot.trans hh) (by omega)
    (fun e he => hAvoid e (mem_union_left _ he)) (fun e he => hAvoid e (mem_union_right _ he))
  obtain ⟨hUW,hU4⟩ := mem_powersetCard.mp hU
  refine ⟨c.retainAndEnter S U (P.pureAAASubset c hS) hUW
    (P.card_each ⟨S,(mem_filter.mp hS).1⟩) hU4,?_⟩
  rwa [P.r_of_weighted_cost c S U hr hS hUW hU4,hWWW]

#print axioms WWWTwo_cert_labeled_five_marks
#print axioms WWWTwo_five_marks_le_two_red
#print axioms Pack.zeroToPositive_of_p_six_h_five

end EFLF3.WeakCut
