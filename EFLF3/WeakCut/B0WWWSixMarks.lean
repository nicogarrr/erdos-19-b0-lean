module

public import EFLF3.WeakCut.B0WWWSixTables

@[expose] public section
namespace EFLF3.WeakCut
open Finset

private theorem WWWCertOfRow {cross : Bool} {i j : Fin 25} (h : WWWSixRowValid cross i j) :
    ∃ C, B0WeightedCert univ {B0StdWWW}
      {WWWSixRoot cross,WWWAllowedEdge i,WWWAllowedEdge j} C
      (6 - ({WWWSixRoot cross,WWWAllowedEdge i,WWWAllowedEdge j} : B0SmallFamily).card) 1 := by
  let k := WWWSixLookup cross i j
  let p := WWWSixPerm k
  let F := (Finset.mapEmbedding p.toEmbedding).toEmbedding
  let d := WWWSixTemplate (WWWSixIndex k)
  have hRed : d.red.map F = {WWWSixRoot cross,WWWAllowedEdge i,WWWAllowedEdge j} := h.2
  have hT : ({B0StdWWW} : B0SmallFamily).map F = {B0StdWWW} := by
    rw [map_singleton]
    exact congrArg singleton h.1
  have hW : (univ : B0SmallSet).map p.toEmbedding = univ := by
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [card_map]
  have hc : d.red.card = ({WWWSixRoot cross,WWWAllowedEdge i,WWWAllowedEdge j} : B0SmallFamily).card := by
    rw [← hRed,card_map]
  have hC : B0WeightedCert (univ : B0SmallSet) {B0StdWWW} d.red d.cuts (6-d.red.card) 1 :=
    (wwwSixAllTemplates (WWWSixIndex k)).toWeighted
  have hMapped := hC.map p.toEmbedding
  change B0WeightedCert ((univ : B0SmallSet).map p.toEmbedding) (({B0StdWWW} : B0SmallFamily).map F)
    (d.red.map F) (d.cuts.map F) (6-d.red.card) 1 at hMapped
  rw [hW,hT,hRed,hc] at hMapped
  exact ⟨_,hMapped⟩

/-- Root normalization reduces the two- or three-red case to the checked
rows. The two residual coordinates may agree for the two-red case. -/
theorem WWW_cert_labeled_six_marks {R : B0SmallFamily} {cross : Bool}
    (hAllowed : R ⊆ WWWAllowedEdges) (he : WWWSixRoot cross ∈ R)
    (hR₂ : 2 ≤ R.card) (hR₃ : R.card ≤ 3) :
    ∃ C, B0WeightedCert univ {B0StdWWW} R C (6-R.card) 1 := by
  classical
  let e := WWWSixRoot cross
  let D := R.erase e
  have hD : D.card = R.card - 1 := card_erase_of_mem he
  have produce {f g : B0SmallSet} (hf : f ∈ D) (hg : g ∈ D)
      (hR : ({e,f,g} : B0SmallFamily) = R) :
      ∃ C, B0WeightedCert univ {B0StdWWW} R C (6-R.card) 1 := by
    have hf' := hAllowed (mem_erase.mp hf).2
    have hg' := hAllowed (mem_erase.mp hg).2
    rw [← WWWAllowedEdge_surj] at hf' hg'
    obtain ⟨i,_,hI⟩ := mem_image.mp hf'
    obtain ⟨j,_,hJ⟩ := mem_image.mp hg'
    have hi : WWWAllowedEdge i ≠ WWWSixRoot cross := hI ▸ (mem_erase.mp hf).1
    have hj : WWWAllowedEdge j ≠ WWWSixRoot cross := hJ ▸ (mem_erase.mp hg).1
    rcases le_total i j with H | H
    · have hCert := WWWCertOfRow (wwwSixAllRows cross i j H hi hj)
      rw [hI,hJ,← show e = WWWSixRoot cross from rfl,hR] at hCert
      exact hCert
    · have hCert := WWWCertOfRow (wwwSixAllRows cross j i H hj hi)
      have hSwap : ({e,g,f} : B0SmallFamily) = {e,f,g} := by rw [pair_comm g f]
      rw [hI,hJ,← show e = WWWSixRoot cross from rfl,hSwap,hR] at hCert
      exact hCert
  by_cases h : D.card = 1
  · obtain ⟨f,hf⟩ := card_eq_one.mp h
    have hfm : f ∈ D := hf.symm ▸ mem_singleton_self f
    apply produce hfm hfm
    have hEq : ({e,f} : B0SmallFamily) = R := by rw [← hf,insert_erase he]
    simpa using hEq
  · have h₂ : D.card = 2 := by omega
    obtain ⟨f,g,_,hfg⟩ := card_eq_two.mp h₂
    have hfm : f ∈ D := hfg.symm ▸ mem_insert_self _ _
    have hgm : g ∈ D := hfg.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    apply produce hfm hgm
    rw [← hfg,insert_erase he]

/-- Convert the singleton-WWW forced-cost presentation to the signed cost
with one WWW indicator. -/
theorem B0ForcedCost_oneWWW (T : Finset Point) (R B : Finset (Finset Point)) (U : Finset Point) :
    B0ForcedCost {T} R U + (B.filter (· ⊆ U)).card = wwwSignedCost T R B U := by
  unfold B0ForcedCost wwwSignedCost signedCost
  rw [Nat.add_assoc]
  congr 1
  by_cases H : (T ∩ U).card = 2 <;> simp [filter_singleton,H]

/-- Six allowed marks and at most three red marks around one WWW line always
have a cost-one or cost-two four-entry set. -/
theorem WWW_six_marks_le_three_red {W T : Finset Point} {R B : Finset (Finset Point)}
    (hW : W.card = 8) (hT : T ⊆ W) (hT3 : T.card = 3)
    (hR : R ⊆ W.powersetCard 2) (hB : B ⊆ W.powersetCard 2) (hRB : Disjoint R B)
    (hTot : R.card + B.card = 6) (hRc : R.card ≤ 3)
    (hRavoid : ∀ e ∈ R, ¬ e ⊆ T) (hBavoid : ∀ e ∈ B, ¬ e ⊆ T) :
    ∃ U ∈ W.powersetCard 4, wwwSignedCost T R B U = 1 ∨ wwwSignedCost T R B U = 2 := by
  classical
  by_cases hRsmall : R.card ≤ 1
  · exact WWW_witness_of_strict_mean hW hT hT3 hR hB hRavoid hBavoid (by omega)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨i,hi,hTmap,heMap⟩ := B0_label_WWW_and_edge hW hT hT3 (hR he) (hRavoid e he)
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
  have hAllowed : R₀ ⊆ WWWAllowedEdges := by
    intro f hf
    obtain ⟨hp,hm⟩ := mem_filter.mp hf
    rw [WWWAllowedEdges_eq]
    refine mem_filter.mpr ⟨hp,fun hsub => hRavoid (F f) hm ?_⟩
    rw [← hTmap]
    exact map_subset_map.mpr hsub
  obtain ⟨cross,hE⟩ : ∃ cross, (WWWSixRoot cross).map i = e := by
    rcases heMap with H | H
    · exact ⟨true,H⟩
    · exact ⟨false,H⟩
  have hRoot : WWWSixRoot cross ∈ R₀ := by
    apply mem_filter.mpr
    refine ⟨?_,?_⟩
    · cases cross <;> decide
    · change (WWWSixRoot cross).map i ∈ R
      rwa [hE]
  obtain ⟨C,hC⟩ := WWW_cert_labeled_six_marks hAllowed hRoot (by omega) (by omega)
  have ht : ({B0StdWWW} : B0SmallFamily).map F = {T} := by
    rw [map_singleton]
    exact congrArg singleton hTmap
  have hC' := hC.map i
  change B0WeightedCert ((univ : B0SmallSet).map i) (({B0StdWWW} : B0SmallFamily).map F)
    (R₀.map F) (C.map F) (6-R₀.card) 1 at hC'
  rw [hi,ht,hMap,hCard] at hC'
  have hB' : B.card = 6-R.card := by omega
  have hFor := hC'.witness hB hB' hRB (fun f hf t ht => (mem_singleton.mp ht).symm ▸ hBavoid f hf)
  simpa only [B0ForcedCost_oneWWW] using hFor

/-- Exact (6,6,1) B0 field. The q=1 premise follows from tally. -/
theorem Pack.zeroToPositive_of_p_six_h_six (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 6) (hh : P.h c = 6) : P.B0Target := by
  have ht := P.tally c
  have hq : P.q c = 1 := by omega
  obtain ⟨S,hS,hSc⟩ := P.exists_retainAAA_le_marks c (t := 3) (by omega)
  obtain ⟨T,hT,hTW,hT3,hInd⟩ := P.exists_uniqueWWW c hq
  obtain ⟨hR,hB,hRB,hRc,hTot⟩ := P.markGraphs_spec c S
  have hav := P.markGraphs_avoidWWW c S hT
  obtain ⟨U,hU,hCost⟩ := WWW_six_marks_le_three_red c.card_W hTW hT3 hR hB hRB (hTot.trans hh) (by omega)
    (fun e he => hav e (mem_union_left _ he)) (fun e he => hav e (mem_union_right _ he))
  obtain ⟨hUW,hU4⟩ := mem_powersetCard.mp hU
  refine ⟨c.retainAndEnter S U (P.pureAAASubset c hS) hUW
    (P.card_each ⟨S,(mem_filter.mp hS).1⟩) hU4,?_⟩
  rwa [P.r_of_signedGraph_with_WWW c S U hr hS hUW hU4,hInd,← wwwSignedCost]

#print axioms WWW_cert_labeled_six_marks
#print axioms WWW_six_marks_le_three_red
#print axioms Pack.zeroToPositive_of_p_six_h_six

end EFLF3.WeakCut
