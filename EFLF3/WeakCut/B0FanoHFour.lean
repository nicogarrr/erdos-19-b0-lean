module

public import EFLF3.WeakCut.B0HighPLowHCheckpoint

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- The same weighted certificate works with any smaller blue budget. -/
theorem B0WeightedCert.weakenBlue {α : Type*} [DecidableEq α] {W : Finset α}
    {T R C : Finset (Finset α)} {n n' m : ℕ}
    (h : B0WeightedCert W T R C n m) (hN : n' ≤ n) : B0WeightedCert W T R C n' m :=
  ⟨h.choices,h.forcedPos,h.forcedLe,h.capEach,(Nat.mul_le_mul_right m hN).trans_lt h.gap⟩

/-- Transfer the existing two-WWW templates with at most two red edges,
without needing to add or assume an extra blue edge. -/
theorem WWWTwo_cert_with_blueBudget {W T V : Finset Point} {R : Finset (Finset Point)}
    (hW : W.card = 8) (hT : T ⊆ W) (hV : V ⊆ W) (hT3 : T.card = 3) (hV3 : V.card = 3)
    (hLin : (T ∩ V).card ≤ 1) (hR : R ⊆ W.powersetCard 2) (hRc : R.card ≤ 2)
    (hRavoid : ∀ e ∈ R, ∀ t ∈ ({T,V} : Finset (Finset Point)), ¬ e ⊆ t) :
    ∃ C, B0WeightedCert W {T,V} R C (5-R.card) 1 := by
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
  exact ⟨_,hC'⟩

/-- Exact p=7, h=4 B0 field. By tally there are two WWW; the previous
weighted certificates work because their blue budget can only decrease. -/
theorem Pack.zeroToPositive_of_p_seven_h_four (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 7) (hh : P.h c = 4) : P.B0Target := by
  classical
  have ht := P.tally c
  have hq : (P.byACard c 0).card = 2 := show P.q c = 2 by omega
  obtain ⟨T,V,hTV,hWWW⟩ := card_eq_two.mp hq
  have hT : T ∈ P.byACard c 0 := hWWW.symm ▸ mem_insert_self _ _
  have hV : V ∈ P.byACard c 0 := hWWW.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have hT' := (mem_filter.mp hT).1
  have hV' := (mem_filter.mp hV).1
  have hLin := P.card_inter_le_one_of_byACard c hT hV hTV
  obtain ⟨S,hS,hSc⟩ := P.exists_retainAAA_le_marks c (t := 1) (by omega)
  obtain ⟨hR,hB,hRB,hRc,hTot⟩ := P.markGraphs_spec c S
  have hAvoid (e : Finset Point) (he : e ∈ P.markRed c S ∪ P.markBlue c S)
      (t : Finset Point) (ht' : t ∈ ({T,V} : Finset (Finset Point))) : ¬ e ⊆ t :=
    P.markGraphs_avoidWWW c S (hWWW.symm ▸ ht') e he
  obtain ⟨C,hC⟩ := WWWTwo_cert_with_blueBudget c.card_W (P.WWW_subset_W c hT) (P.WWW_subset_W c hV)
    (P.card_each ⟨T,hT'⟩) (P.card_each ⟨V,hV'⟩) hLin hR (by omega)
    (fun e he => hAvoid e (mem_union_left _ he))
  have hC' := hC.weakenBlue (show (P.markBlue c S).card ≤ 5-(P.markRed c S).card by omega)
  obtain ⟨U,hU,hCost⟩ := hC'.witness hB rfl hRB (fun e he => hAvoid e (mem_union_right _ he))
  obtain ⟨hUW,hU4⟩ := mem_powersetCard.mp hU
  refine ⟨c.retainAndEnter S U (P.pureAAASubset c hS) hUW
    (P.card_each ⟨S,(mem_filter.mp hS).1⟩) hU4,?_⟩
  rwa [P.r_of_weighted_cost c S U hr hS hUW hU4,hWWW]

#print axioms Pack.zeroToPositive_of_p_seven_h_four

end EFLF3.WeakCut
