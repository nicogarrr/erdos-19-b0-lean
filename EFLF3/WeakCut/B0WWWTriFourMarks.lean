module

public import EFLF3.WeakCut.B0WWWTriTables
public import EFLF3.WeakCut.B0WWWTriLabel

@[expose] public section
namespace EFLF3.WeakCut
open Finset

private theorem WWWTriCertOfRow {s : Fin 4} {i j : Fin 19} (h : WWWTriRowValid s i j) :
    ∃ C cap, B0WeightedCert univ (WWWTriStd s)
      {WWWTriEdge s i,WWWTriEdge s j} C
      (4 - ({WWWTriEdge s i,WWWTriEdge s j} : B0SmallFamily).card) cap := by
  let k := WWWTriLookup s i j
  let p := WWWTriPerm k
  let F := (Finset.mapEmbedding p.toEmbedding).toEmbedding
  let d := WWWTriTemplate (WWWTriIndex k)
  have hRed : d.red.map F = {WWWTriEdge s i,WWWTriEdge s j} := h.2
  have hWWW : (WWWTriStd d.shape).map F = WWWTriStd s := h.1
  have hW : (univ : B0SmallSet).map p.toEmbedding = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_map]
  have hc : d.red.card = ({WWWTriEdge s i,WWWTriEdge s j} : B0SmallFamily).card := by
    rw [← hRed,card_map]
  have hC : B0WeightedCert (univ : B0SmallSet) (WWWTriStd d.shape) d.red d.cuts (4-d.red.card) d.cap :=
    (wwwTriAllTemplates (WWWTriIndex k)).toWeighted
  have hMapped := hC.map p.toEmbedding
  change B0WeightedCert ((univ : B0SmallSet).map p.toEmbedding) ((WWWTriStd d.shape).map F)
    (d.red.map F) (d.cuts.map F) (4-d.red.card) d.cap at hMapped
  rw [hW,hWWW,hRed,hc] at hMapped
  exact ⟨_,_,hMapped⟩

/-- All sets of at most two allowed red pairs around a labeled three-WWW
shape have a weighted four-set certificate. -/
theorem WWWTri_cert_labeled_four_marks {R : B0SmallFamily} {s : Fin 4}
    (hAllowed : R ⊆ WWWTriEdges s) (hR : R.card ≤ 2) :
    ∃ C cap, B0WeightedCert univ (WWWTriStd s) R C (4-R.card) cap := by
  classical
  have produce {f g : B0SmallSet} (hf : f ∈ R) (hg : g ∈ R)
      (hR : ({f,g} : B0SmallFamily) = R) :
      ∃ C cap, B0WeightedCert univ (WWWTriStd s) R C (4-R.card) cap := by
    have hf' := hAllowed hf
    have hg' := hAllowed hg
    rw [← WWWTriEdge_surj] at hf' hg'
    obtain ⟨i,_,hI⟩ := mem_image.mp hf'
    obtain ⟨j,_,hJ⟩ := mem_image.mp hg'
    rcases le_total i j with H | H
    · have hCert := WWWTriCertOfRow (wwwTriAllRows s i j H)
      rwa [hI,hJ,hR] at hCert
    · have hCert := WWWTriCertOfRow (wwwTriAllRows s j i H)
      rwa [hI,hJ,pair_comm g f,hR] at hCert
  by_cases h0 : R.card = 0
  · rw [card_eq_zero.mp h0]
    exact wwwTriZero s
  by_cases h1 : R.card = 1
  · obtain ⟨f,hf⟩ := card_eq_one.mp h1
    have hfm : f ∈ R := hf.symm ▸ mem_singleton_self f
    exact produce hfm hfm (by simpa using hf.symm)
  · obtain ⟨f,g,_,hfg⟩ := card_eq_two.mp (show R.card = 2 by omega)
    have hfm : f ∈ R := hfg.symm ▸ mem_insert_self _ _
    have hgm : g ∈ R := hfg.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    exact produce hfm hgm hfg.symm

/-- Exact p=6,h=4 B0 field; three WWW follow from tally. The selector
has at most two reds, so the normalized weighted certificates apply. -/
theorem Pack.zeroToPositive_of_p_six_h_four (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 6) (hh : P.h c = 4) : P.B0Target := by
  classical
  have ht := P.tally c
  have hq : P.q c = 3 := by omega
  obtain ⟨i,s,hi,hWWW⟩ := P.label_three_WWW c hq
  obtain ⟨S,hS,hSc⟩ := P.exists_retainAAA_le_marks c (t := 2) (by omega)
  let R := P.markRed c S
  let B := P.markBlue c S
  obtain ⟨hR,hB,hRB,hRc,hTot⟩ := P.markGraphs_spec c S
  let F := (Finset.mapEmbedding i).toEmbedding
  let R₀ := ((univ : B0SmallSet).powersetCard 2).filter (fun g => F g ∈ R)
  have hAvoid (e : Triple) (he : e ∈ R ∪ B) (t : Triple) (ht : t ∈ P.byACard c 0) : ¬ e ⊆ t :=
    P.markGraphs_avoidWWW c S ht e he
  have hP : c.W.powersetCard 2 = ((univ : B0SmallSet).powersetCard 2).map F := by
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
  have hAllowed : R₀ ⊆ WWWTriEdges s := by
    intro f hf
    obtain ⟨hp,hm⟩ := mem_filter.mp hf
    rw [WWWTriEdges_eq]
    refine mem_filter.mpr ⟨hp,fun t ht hCase => ?_⟩
    have hmem : F t ∈ P.byACard c 0 := hWWW ▸ mem_map.mpr ⟨t,ht,rfl⟩
    exact hAvoid (F f) (mem_union_left _ hm) (F t) hmem (map_subset_map.mpr hCase)
  have hRc' : R.card = (P.retainedMarks c S).card := hRc
  obtain ⟨C,cap,hC⟩ := WWWTri_cert_labeled_four_marks hAllowed (by omega)
  have hC' := hC.map i
  change B0WeightedCert ((univ : B0SmallSet).map i) ((WWWTriStd s).map F)
    (R₀.map F) (C.map F) (4-R₀.card) cap at hC'
  rw [hi,hWWW,hMap,hCard] at hC'
  have hTot' : R.card + B.card = 4 := hTot.trans hh
  obtain ⟨U,hU,hCost⟩ := hC'.witness hB (by omega) hRB (fun e he => hAvoid e (mem_union_right _ he))
  obtain ⟨hUW,hU4⟩ := mem_powersetCard.mp hU
  refine ⟨c.retainAndEnter S U (P.pureAAASubset c hS) hUW
    (P.card_each ⟨S,(mem_filter.mp hS).1⟩) hU4,?_⟩
  rwa [P.r_of_weighted_cost c S U hr hS hUW hU4]

/-- Remaining exact B0 fields once all high-p slices are discharged. -/
structure B0AfterPSixSeven : Prop where
  lowPHighH : ∀ (P : Pack) (c : Cut), P.r c = 0 → 5 ≤ P.h c →
    (P.p c ≤ 4 ∨ P.p c = 5 ∧ P.h c ≤ 7) → P.B0Target
  hFourPLeFive : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.h c = 4 → P.p c ≤ 5 → P.B0Target
  pFiveH8 : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.p c = 5 → P.h c = 8 → P.q c = 0 → P.B0Target

/-- Conditional assembler, not a proof of its remaining p≤5 premises. -/
theorem B0AfterPSixSeven.to_zeroToPositive (R : B0AfterPSixSeven) :
    ∀ (P : Pack) (c : Cut), P.r c = 0 → P.B0Target :=
  B0AfterPSeven.to_zeroToPositive
    { lowPHighH := R.lowPHighH
      hFourPLeSix := fun P c hr hh hp => by
        by_cases h6 : P.p c = 6
        · exact P.zeroToPositive_of_p_six_h_four c hr h6 hh
        · exact R.hFourPLeFive P c hr hh (by omega)
      pFiveH8 := R.pFiveH8 }

#print axioms WWWTri_cert_labeled_four_marks
#print axioms Pack.zeroToPositive_of_p_six_h_four
#print axioms B0AfterPSixSeven.to_zeroToPositive

end EFLF3.WeakCut
