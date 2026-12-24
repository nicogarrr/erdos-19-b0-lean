module

public import EFLF3.WeakCut.B0WWWMean

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- With two red edges outside T, the entering sets T+x over the red support
already suffice. Their total signed cost is at most 4 + B.card, while the
support has at least three vertices and every such cost is positive. -/
theorem WWW_witness_two_red_exterior {W T : Finset Point} {R B : Finset (Finset Point)}
    (hT : T ⊆ W) (hT3 : T.card = 3)
    (hR : R ⊆ W.powersetCard 2) (hRc : R.card = 2) (hBc : B.card ≤ 3)
    (hRd : ∀ e ∈ R, Disjoint e T) (hBavoid : ∀ e ∈ B, ¬ e ⊆ T) :
    ∃ U ∈ W.powersetCard 4, wwwSignedCost T R B U = 1 ∨ wwwSignedCost T R B U = 2 := by
  classical
  let X := R.biUnion id
  have hX (e : Finset Point) (he : e ∈ R) : e ⊆ X := fun x hx => mem_biUnion.mpr ⟨e,he,hx⟩
  have hX3 : 3 ≤ X.card := by
    by_contra! H
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < R.card by omega)
    have hEr : (R.erase e).card = 1 := by rw [card_erase_of_mem he,hRc]
    obtain ⟨f,hf'⟩ := card_pos.mp (show 0 < (R.erase e).card by omega)
    obtain ⟨hfne,hf⟩ := mem_erase.mp hf'
    have he2 := (mem_powersetCard.mp (hR he)).2
    have hf2 := (mem_powersetCard.mp (hR hf)).2
    have hE : e = X := eq_of_subset_of_card_le (hX e he) (by omega)
    have hF : f = X := eq_of_subset_of_card_le (hX f hf) (by omega)
    exact hfne (hF.trans hE.symm)
  let U (x : Point) := T ∪ {x}
  have hRed (x : Point) : R.filter (fun e => (e ∩ U x).card = 1) = R.filter (x ∈ ·) := by
    apply filter_congr
    intro e he
    have hD := disjoint_iff_inter_eq_empty.mp (hRd e he)
    dsimp [U]
    rw [inter_union_distrib_left,hD,empty_union]
    by_cases H : x ∈ e
    · rw [inter_eq_right.mpr (singleton_subset_iff.mpr H),card_singleton]
      simp [H]
    · have hI : e ∩ ({x} : Finset Point) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
        H ((mem_singleton.mp (mem_inter.mp hy).2) ▸ (mem_inter.mp hy).1)
      rw [hI,card_empty]
      simp [H]
  have hEnter (x : Point) (hx : x ∈ X) : U x ∈ W.powersetCard 4 := by
    obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
    have hxt : x ∉ T := disjoint_left.mp (hRd e he) hxe
    have hxW := (mem_powersetCard.mp (hR he)).1 hxe
    refine mem_powersetCard.mpr ⟨union_subset hT (singleton_subset_iff.mpr hxW),?_⟩
    have hDis : Disjoint T ({x} : Finset Point) := disjoint_left.mpr fun y hy hy' =>
      hxt ((mem_singleton.mp hy') ▸ hy)
    rw [card_union_of_disjoint hDis,hT3,card_singleton]
  have hCost (x : Point) : wwwSignedCost T R B (U x) =
      (R.filter (x ∈ ·)).card + (B.filter (· ⊆ U x)).card := by
    have hZ : T ∩ U x = T := inter_eq_left.mpr subset_union_left
    simp [wwwSignedCost,signedCost,hRed,hZ,hT3]
  have hRedSum : (∑ x ∈ X, (R.filter (x ∈ ·)).card) ≤ 4 := by
    calc
      _ = ∑ e ∈ R, (X.filter (· ∈ e)).card := by
        simp only [card_eq_sum_ones,sum_filter]
        exact sum_comm
      _ ≤ ∑ _e ∈ R, 2 := by
        apply sum_le_sum
        intro e he
        have hs : X.filter (· ∈ e) ⊆ e := fun x hx => (mem_filter.mp hx).2
        simpa [(mem_powersetCard.mp (hR he)).2] using card_le_card hs
      _ = 4 := by rw [sum_const_nat (fun _ _ => rfl),hRc]
  have hBlueSum : (∑ x ∈ X, (B.filter (· ⊆ U x)).card) ≤ 3 := by
    calc
      _ = ∑ e ∈ B, (X.filter fun x => e ⊆ U x).card := by
        simp only [card_eq_sum_ones,sum_filter]
        exact sum_comm
      _ ≤ ∑ _e ∈ B, 1 := by
        apply sum_le_sum
        intro e he
        obtain ⟨z,hz⟩ := sdiff_nonempty.mpr (hBavoid e he)
        have ⟨hze,hzt⟩ := mem_sdiff.mp hz
        apply card_le_one.mpr
        intro a ha b hb
        have hza : z ∈ ({a} : Finset Point) := (mem_union.mp ((mem_filter.mp ha).2 hze)).resolve_left hzt
        have hzb : z ∈ ({b} : Finset Point) := (mem_union.mp ((mem_filter.mp hb).2 hze)).resolve_left hzt
        exact (mem_singleton.mp hza).symm.trans (mem_singleton.mp hzb)
      _ ≤ 3 := by rw [sum_const_nat (fun _ _ => rfl),Nat.mul_one]; exact hBc
  by_contra H
  have hLower : ∀ x ∈ X, 3 ≤ wwwSignedCost T R B (U x) := by
    intro x hx
    have H₁ : wwwSignedCost T R B (U x) ≠ 1 := fun J => H ⟨_,hEnter x hx,Or.inl J⟩
    have H₂ : wwwSignedCost T R B (U x) ≠ 2 := fun J => H ⟨_,hEnter x hx,Or.inr J⟩
    have hP : 0 < (R.filter (x ∈ ·)).card := by
      obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
      exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hxe⟩⟩
    rw [hCost] at H₁ H₂ ⊢
    omega
  have hL := sum_le_sum hLower
  rw [sum_const_nat (fun _ _ => rfl)] at hL
  simp only [hCost,sum_add_distrib] at hL
  omega

#print axioms WWW_witness_two_red_exterior


/-- On eight vertices, five marks avoiding pairs of one WWW line have a
four-entry exit whenever at most two marks are red. -/
theorem WWW_five_marks_le_two_red {W T : Finset Point} {R B : Finset (Finset Point)}
    (hW : W.card = 8) (hT : T ⊆ W) (hT3 : T.card = 3)
    (hR : R ⊆ W.powersetCard 2) (hB : B ⊆ W.powersetCard 2)
    (hTot : R.card + B.card = 5) (hRc : R.card ≤ 2)
    (hRavoid : ∀ e ∈ R, ¬ e ⊆ T) (hBavoid : ∀ e ∈ B, ¬ e ⊆ T) :
    ∃ U ∈ W.powersetCard 4, wwwSignedCost T R B U = 1 ∨ wwwSignedCost T R B U = 2 := by
  classical
  by_cases hr₂ : R.card = 2
  · by_cases hD : ∀ e ∈ R, Disjoint e T
    · exact WWW_witness_two_red_exterior hT hT3 hR hr₂ (by omega) hD hBavoid
    · push Not at hD
      obtain ⟨e,he,hd⟩ := hD
      have hP : 0 < (R.filter fun f => ¬ Disjoint f T).card := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hd⟩⟩
      exact WWW_witness_of_strict_mean hW hT hT3 hR hB hRavoid hBavoid (by omega)
  · exact WWW_witness_of_strict_mean hW hT hT3 hR hB hRavoid hBavoid (by omega)

/-- Exact B0 at (p,h,q)=(7,5,1), with no premise beyond the original pack,
cut, and p/h/r profile. The single old WWW line follows by tally. -/
theorem Pack.zeroToPositive_of_p_seven_h_five (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 7) (hh : P.h c = 5) : P.B0Target := by
  have ht := P.tally c
  have hq : P.q c = 1 := by omega
  obtain ⟨S,hS,hSc⟩ := P.exists_retainAAA_le_marks c (t := 2) (by omega)
  obtain ⟨T,hT,hTW,hT3,hInd⟩ := P.exists_uniqueWWW c hq
  obtain ⟨hR,hB,_,hRc,hTot⟩ := P.markGraphs_spec c S
  have hav := P.markGraphs_avoidWWW c S hT
  obtain ⟨U,hU,hCost⟩ := WWW_five_marks_le_two_red c.card_W hTW hT3 hR hB (hTot.trans hh) (by omega)
    (fun e he => hav e (mem_union_left _ he)) (fun e he => hav e (mem_union_right _ he))
  obtain ⟨hUW,hU4⟩ := mem_powersetCard.mp hU
  refine ⟨c.retainAndEnter S U (P.pureAAASubset c hS) hUW
    (P.card_each ⟨S,(mem_filter.mp hS).1⟩) hU4,?_⟩
  rwa [P.r_of_signedGraph_with_WWW c S U hr hS hUW hU4,hInd,← wwwSignedCost]

#print axioms WWW_five_marks_le_two_red
#print axioms Pack.zeroToPositive_of_p_seven_h_five

end EFLF3.WeakCut
