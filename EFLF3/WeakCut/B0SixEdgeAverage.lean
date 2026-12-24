module

public import EFLF3.WeakCut.B0SignedGraph

@[expose] public section

namespace EFLF3.WeakCut
open Finset

private theorem CountZero {D X : Finset Point} (h : X ⊆ D) :
    ((D.powersetCard 2).filter fun K => (X ∩ K).card = 0).card = (D.card - X.card).choose 2 := by
  have hEq : (D.powersetCard 2).filter (fun K => (X ∩ K).card = 0) =
      (D \ X).powersetCard 2 := by
    ext K
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨hK,h2⟩,hZ⟩
      refine ⟨fun x hx => mem_sdiff.mpr ⟨hK hx,?_⟩,h2⟩
      intro hX
      have hxI := mem_inter.mpr ⟨hX,hx⟩
      rw [card_eq_zero.mp hZ] at hxI
      exact notMem_empty _ hxI
    · rintro ⟨hK,h2⟩
      refine ⟨⟨fun _ hx => (mem_sdiff.mp (hK hx)).1,h2⟩,card_eq_zero.mpr ?_⟩
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (mem_sdiff.mp (hK (mem_inter.mp hx).2)).2 (mem_inter.mp hx).1
  rw [hEq,card_powersetCard,card_sdiff_of_subset h]

private theorem CountFull {D X : Finset Point} (h : X ⊆ D) (hx : X.card ≤ 2) :
    ((D.powersetCard 2).filter fun K => X ⊆ K).card = (D.card - X.card).choose (2-X.card) :=
  card_filter_powersetCard_subset X D 2 h hx

private theorem CountSingle {D X : Finset Point} (h : X ⊆ D) (hd : D.card = 6)
    (hX : X.card = 2) : ((D.powersetCard 2).filter fun K => (X ∩ K).card = 1).card = 8 := by
  let A := D.powersetCard 2
  let Z := A.filter fun K => (X ∩ K).card = 0
  let I := A.filter fun K => (X ∩ K).card = 1
  let F := A.filter fun K => X ⊆ K
  have hA : A.card = 15 := by dsimp [A]; rw [card_powersetCard,hd]; decide
  have hZ : Z.card = 6 := by dsimp [Z,A]; rw [CountZero h,hd,hX]; decide
  have hF : F.card = 1 := by dsimp [F,A]; rw [CountFull h (by omega),hd,hX]; decide
  have hEq : Z ∪ I ∪ F = A := by
    ext K
    simp only [Z,I,F,mem_union,mem_filter]
    constructor
    · tauto
    · intro hK
      have hc := card_le_card (s:=X ∩ K) (t:=X) inter_subset_left
      have hn : (X ∩ K).card = 0 ∨ (X ∩ K).card = 1 ∨ (X ∩ K).card = 2 := by omega
      rcases hn with hz | hi | hf
      · exact Or.inl (Or.inl ⟨hK,hz⟩)
      · exact Or.inl (Or.inr ⟨hK,hi⟩)
      · have hEq : X ∩ K = X := eq_of_subset_of_card_le inter_subset_left (by omega)
        exact Or.inr ⟨hK, inter_eq_left.mp hEq⟩
  have hZI : Disjoint Z I := disjoint_left.mpr fun _ h₁ h₂ => by
    have H := (mem_filter.mp h₁).2
    have J := (mem_filter.mp h₂).2
    omega
  have hZF : Disjoint Z F := disjoint_left.mpr fun K h₁ h₂ => by
    have H := (mem_filter.mp h₁).2
    have J : X ∩ K = X := inter_eq_left.mpr (mem_filter.mp h₂).2
    rw [J,hX] at H
    omega
  have hIF : Disjoint I F := disjoint_left.mpr fun K h₁ h₂ => by
    have H := (mem_filter.mp h₁).2
    have J : X ∩ K = X := inter_eq_left.mpr (mem_filter.mp h₂).2
    rw [J,hX] at H
    omega
  have hT := congrArg Finset.card hEq
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hZF,hIF⟩),
    card_union_of_disjoint hZI,hA,hZ,hF] at hT
  change I.card = 8
  omega

private theorem blueCount {W e g : Finset Point} (hW : W.card = 8)
    (he : e ∈ W.powersetCard 2) (hg : g ∈ W.powersetCard 2) (hne : g ≠ e) :
    (((W \ e).powersetCard 2).filter fun K => g ⊆ e ∪ K).card =
      (if Disjoint g e then 1 else 5) := by
  have ⟨heW,he2⟩ := mem_powersetCard.mp he
  have ⟨hgW,hg2⟩ := mem_powersetCard.mp hg
  have hD : (W \ e).card = 6 := by rw [card_sdiff_of_subset heW,hW,he2]
  have hX : g \ e ⊆ W \ e := fun _ h => mem_sdiff.mpr ⟨hgW (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have h₁ : (g \ e).card ≤ 2 := hg2 ▸ card_le_card sdiff_subset
  have hEq : ((W \ e).powersetCard 2).filter (fun K => g ⊆ e ∪ K) =
      ((W \ e).powersetCard 2).filter fun K => g \ e ⊆ K := by
    ext K
    simp only [mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h x hx
      exact (mem_union.mp (h (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2
    · intro h x hx
      by_cases H : x ∈ e
      · exact mem_union_left _ H
      · exact mem_union_right _ (h (mem_sdiff.mpr ⟨hx,H⟩))
  rw [hEq,CountFull hX h₁,hD]
  by_cases h : Disjoint g e
  · have hC : (g \ e).card = 2 := by rwa [sdiff_eq_left.mpr h]
    simp [h,hC]
  · have hI : 0 < (g ∩ e).card := by
      rw [disjoint_iff_inter_eq_empty] at h
      exact card_pos.mpr (ne_empty_iff_nonempty.mp h)
    have hXpos : 0 < (g \ e).card := by
      apply card_pos.mpr
      rw [sdiff_nonempty]
      exact fun H => hne (eq_of_subset_of_card_le H (by omega))
    have hc := card_inter_add_card_sdiff g e
    have hC : (g \ e).card = 1 := by omega
    rw [hC,ite_eq_right h]
    decide

private theorem redCount {W e g : Finset Point} (hW : W.card = 8)
    (he : e ∈ W.powersetCard 2) (hg : g ∈ W.powersetCard 2) (hne : g ≠ e) :
    (((W \ e).powersetCard 2).filter fun K => (g ∩ (e ∪ K)).card = 1).card =
      (if Disjoint g e then 8 else 10) := by
  have ⟨heW,he2⟩ := mem_powersetCard.mp he
  have ⟨hgW,hg2⟩ := mem_powersetCard.mp hg
  have hD : (W \ e).card = 6 := by rw [card_sdiff_of_subset heW,hW,he2]
  have hX : g \ e ⊆ W \ e := fun _ h => mem_sdiff.mpr ⟨hgW (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩
  have split (K : Finset Point) (hK : K ⊆ W \ e) :
      (g ∩ (e ∪ K)).card = (g ∩ e).card + ((g \ e) ∩ K).card := by
    rw [inter_union_distrib_left]
    have hDis : Disjoint (g ∩ e) (g ∩ K) := by
      apply disjoint_left.mpr
      intro x hx hxK
      exact (mem_sdiff.mp (hK (mem_inter.mp hxK).2)).2 (mem_inter.mp hx).2
    have hEq : g ∩ K = (g \ e) ∩ K := by
      ext x
      simp only [mem_inter,mem_sdiff]
      exact ⟨fun H => ⟨⟨H.1,(mem_sdiff.mp (hK H.2)).2⟩,H.2⟩,fun H => ⟨H.1.1,H.2⟩⟩
    rw [card_union_of_disjoint hDis,hEq]
  by_cases h : Disjoint g e
  · have hI : (g ∩ e).card = 0 := by rw [disjoint_iff_inter_eq_empty.mp h,card_empty]
    have hC : (g \ e).card = 2 := by rwa [sdiff_eq_left.mpr h]
    have H : ((W \ e).powersetCard 2).filter (fun K => (g ∩ (e ∪ K)).card = 1) =
        ((W \ e).powersetCard 2).filter fun K => ((g \ e) ∩ K).card = 1 := by
      ext K
      simp only [mem_filter]
      refine and_congr_right fun hK => ?_
      rw [split K (mem_powersetCard.mp hK).1,hI,Nat.zero_add]
    rw [H,CountSingle hX hD hC,ite_eq_left h]
  · have hIpos : 0 < (g ∩ e).card := by
      rw [disjoint_iff_inter_eq_empty] at h
      exact card_pos.mpr (ne_empty_iff_nonempty.mp h)
    have hXpos : 0 < (g \ e).card := by
      apply card_pos.mpr
      rw [sdiff_nonempty]
      exact fun H => hne (eq_of_subset_of_card_le H (by omega))
    have hc := card_inter_add_card_sdiff g e
    have hI : (g ∩ e).card = 1 := by omega
    have hC : (g \ e).card = 1 := by omega
    have H : ((W \ e).powersetCard 2).filter (fun K => (g ∩ (e ∪ K)).card = 1) =
        ((W \ e).powersetCard 2).filter fun K => ((g \ e) ∩ K).card = 0 := by
      ext K
      simp only [mem_filter]
      refine and_congr_right fun hK => ?_
      rw [split K (mem_powersetCard.mp hK).1,hI]
      omega
    rw [H,CountZero hX,hD,hC,ite_eq_right h]
    decide

#print axioms blueCount
#print axioms redCount


/-- Exact signed-cost sum over the fifteen four-sets containing a fixed blue
edge e. The correction terms are the savings from disjoint blue/red edges. -/
theorem signedCost_condition_blue {W e : Finset Point} {R B : Finset (Finset Point)}
    (hW : W.card = 8) (hr : R ⊆ W.powersetCard 2) (hb : B ⊆ W.powersetCard 2)
    (hRB : Disjoint R B) (he : e ∈ B) :
    (∑ K ∈ (W \ e).powersetCard 2, signedCost R B (e ∪ K)) +
      4 * ((B.erase e).filter fun g => Disjoint g e).card +
      2 * (R.filter fun g => Disjoint g e).card =
      15 + 5 * (B.card-1) + 10 * R.card := by
  classical
  let N := (W \ e).powersetCard 2
  let Cb (g : Finset Point) := (N.filter fun K => g ⊆ e ∪ K).card
  let Cr (g : Finset Point) := (N.filter fun K => (g ∩ (e ∪ K)).card = 1).card
  have he' := hb he
  have ⟨heW,he2⟩ := mem_powersetCard.mp he'
  have hD : (W \ e).card = 6 := by rw [card_sdiff_of_subset heW,hW,he2]
  have hN : N.card = 15 := by dsimp [N]; rw [card_powersetCard,hD]; decide
  have hCe : Cb e = 15 := by
    have H : N.filter (fun K => e ⊆ e ∪ K) = N := filter_true_of_mem fun _ _ => subset_union_left
    dsimp [Cb]; rw [H,hN]
  have hsB : ∑ K ∈ N, (B.filter fun g => g ⊆ e ∪ K).card = ∑ g ∈ B, Cb g := by
    simp only [Cb,card_eq_sum_ones, sum_filter]
    exact sum_comm
  have hsR : ∑ K ∈ N, (R.filter fun g => (g ∩ (e ∪ K)).card = 1).card = ∑ g ∈ R, Cr g := by
    simp only [Cr,card_eq_sum_ones, sum_filter]
    exact sum_comm
  have hsb : (∑ g ∈ B.erase e, Cb g) + 4 * ((B.erase e).filter fun g => Disjoint g e).card =
      5 * (B.card-1) := by
    calc
      _ = ∑ g ∈ B.erase e, (Cb g + 4 * (if Disjoint g e then (1 : ℕ) else 0)) := by
        rw [sum_add_distrib,← mul_sum]
        congr 1
        rw [card_eq_sum_ones, sum_filter]
      _ = (B.erase e).card * 5 := by
        apply sum_const_nat
        intro g hg
        dsimp [Cb,N]; rw [blueCount hW he' (hb (mem_of_mem_erase hg)) (mem_erase.mp hg).1]
        split <;> decide
      _ = _ := by rw [card_erase_of_mem he,Nat.mul_comm]
  have hsr : (∑ g ∈ R, Cr g) + 2 * (R.filter fun g => Disjoint g e).card = 10 * R.card := by
    calc
      _ = ∑ g ∈ R, (Cr g + 2 * (if Disjoint g e then (1 : ℕ) else 0)) := by
        rw [sum_add_distrib,← mul_sum]
        congr 1
        rw [card_eq_sum_ones, sum_filter]
      _ = R.card * 10 := by
        apply sum_const_nat
        intro g hg
        have hne : g ≠ e := fun H => disjoint_left.mp hRB (H ▸ hg) he
        dsimp [Cr,N]; rw [redCount hW he' (hr hg) hne]
        split <;> decide
      _ = _ := Nat.mul_comm _ _
  change (∑ K ∈ N, signedCost R B (e ∪ K)) + _ + _ = _
  simp only [signedCost,sum_add_distrib]
  rw [hsR,hsB,← sum_erase_add _ _ he,hCe]
  omega

/-- A strict conditioned sum gives a genuine witness, with no enumeration. -/
theorem signedCost_of_strict_blue {W e : Finset Point} {R B : Finset (Finset Point)}
    (hW : W.card = 8) (heW : e ∈ W.powersetCard 2) (he : e ∈ B)
    (h : (∑ K ∈ (W \ e).powersetCard 2, signedCost R B (e ∪ K)) < 45) :
    ∃ U ∈ W.powersetCard 4, signedCost R B U = 1 ∨ signedCost R B U = 2 := by
  classical
  let N := (W \ e).powersetCard 2
  have ⟨heW',he2⟩ := mem_powersetCard.mp heW
  have hD : (W \ e).card = 6 := by rw [card_sdiff_of_subset heW',hW,he2]
  have hN : N.card = 15 := by dsimp [N]; rw [card_powersetCard,hD]; decide
  by_contra H
  have hLo : ∀ K ∈ N, 3 ≤ signedCost R B (e ∪ K) := by
    intro K hK
    have ⟨hK',h2⟩ := mem_powersetCard.mp hK
    have hd : Disjoint e K := disjoint_left.mpr fun _ hx hk => (mem_sdiff.mp (hK' hk)).2 hx
    have hU : e ∪ K ∈ W.powersetCard 4 := by
      refine mem_powersetCard.mpr ⟨union_subset heW' (hK'.trans sdiff_subset),?_⟩
      rw [card_union_of_disjoint hd,he2,h2]
    have hm : e ∈ B.filter fun g => g ⊆ e ∪ K := mem_filter.mpr ⟨he,subset_union_left⟩
    have hp : 0 < (B.filter fun g => g ⊆ e ∪ K).card := card_pos.mpr ⟨e,hm⟩
    have hpos : 0 < signedCost R B (e ∪ K) := by unfold signedCost; omega
    have H₁ : signedCost R B (e ∪ K) ≠ 1 := fun J => H ⟨_,hU,Or.inl J⟩
    have H₂ : signedCost R B (e ∪ K) ≠ 2 := fun J => H ⟨_,hU,Or.inr J⟩
    omega
  have hl := sum_le_sum hLo
  rw [sum_const_nat (fun _ _ => rfl),hN] at hl
  change (∑ K ∈ N, signedCost R B (e ∪ K)) < 45 at h
  omega

#print axioms signedCost_condition_blue
#print axioms signedCost_of_strict_blue

end EFLF3.WeakCut
