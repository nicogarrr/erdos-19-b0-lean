module

public import EFLF3.WeakCut.B0H8BlueMin

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- All-blue exception: average over the 15 four-sets containing a sparse
edge. At most five other edges occur five times; the others occur once. -/
theorem B0H8_blue_only (G : B0SmallFamily)
    (hG : G ⊆ (univ : B0SmallSet).powersetCard 2) (hGc : G.card = 8) :
    ∃ U ∈ (univ : B0SmallSet).powersetCard 4,
      (G.filter (· ⊆ U)).card = 1 ∨ (G.filter (· ⊆ U)).card = 2 := by
  classical
  obtain ⟨x,y,hxy,he,hD⟩ := B0H8_exists_sparse_blue_edge G hG hGc
  let e : B0SmallSet := {x,y}
  let N := ((univ : B0SmallSet).powersetCard 4).filter (e ⊆ ·)
  let I := (G.erase e).filter (fun g => ¬ Disjoint g e)
  let J := (G.erase e).filter (fun g => Disjoint g e)
  let C (g : B0SmallSet) := (N.filter (g ⊆ ·)).card
  have hec : e.card = 2 := card_pair hxy
  have hU8 : (univ : B0SmallSet).card = 8 := by decide
  have hN : N.card = 15 := by
    dsimp [N]
    rw [card_filter_powersetCard_subset e univ 4 (subset_univ _) (by omega),hec,hU8]
    decide
  have hNC g (hg : g ∈ G) (hne : g ≠ e) : C g = if Disjoint g e then 1 else 5 := by
    have hEq : N.filter (g ⊆ ·) = ((univ : B0SmallSet).powersetCard 4).filter ((g ∪ e) ⊆ ·) := by
      ext U
      simp only [N,mem_filter,union_subset_iff]
      tauto
    have hgc := (mem_powersetCard.mp (hG hg)).2
    change (N.filter (g ⊆ ·)).card = _
    rw [hEq]
    by_cases h : Disjoint g e
    · have hcard : (g ∪ e).card = 4 := by rw [card_union_of_disjoint h,hgc,hec]
      rw [card_filter_powersetCard_subset (g ∪ e) univ 4 (subset_univ _) (by omega),hcard,hU8,ite_eq_left h]
      decide
    · have hh : 0 < (g ∩ e).card := by
        apply Nat.pos_of_ne_zero
        intro h0
        exact h (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp h0))
      have hlt : (g ∩ e).card < 2 := by
        by_contra! H
        have E : g ∩ e = g := eq_of_subset_of_card_le inter_subset_left (by omega)
        have S : g ⊆ e := E ▸ inter_subset_right
        exact hne (eq_of_subset_of_card_le S (by omega))
      have hAdd := card_union_add_card_inter g e
      have hcard : (g ∪ e).card = 3 := by omega
      rw [card_filter_powersetCard_subset (g ∪ e) univ 4 (subset_univ _) (by omega),hcard,hU8,ite_eq_right h]
      decide
  have hIeq : I = (B0H8Inc G x ∪ B0H8Inc G y).erase e := by
    ext g
    simp only [I,mem_filter,mem_erase,mem_union,B0H8Inc]
    constructor
    · rintro ⟨⟨hge,hg⟩,hD'⟩
      have hE : x ∈ g ∨ y ∈ g := by
        by_contra! H
        exact hD' (disjoint_left.mpr fun z hzg hze => by
          simp only [e,mem_insert,mem_singleton] at hze
          rcases hze with rfl | rfl
          · exact H.1 hzg
          · exact H.2 hzg)
      exact ⟨hge,hE.elim (fun h => Or.inl ⟨hg,h⟩) (fun h => Or.inr ⟨hg,h⟩)⟩
    · rintro ⟨hge,(⟨hg,hxg⟩ | ⟨hg,hyg⟩)⟩
      · exact ⟨⟨hge,hg⟩,fun h => disjoint_left.mp h hxg (mem_insert_self _ _)⟩
      · exact ⟨⟨hge,hg⟩,fun h => disjoint_left.mp h hyg (mem_insert_of_mem (mem_singleton_self _))⟩
  have hI : I.card ≤ 5 := by
    have hY : e ∈ B0H8Inc G x ∩ B0H8Inc G y := mem_inter.mpr
      ⟨mem_filter.mpr ⟨he,mem_insert_self _ _⟩,mem_filter.mpr ⟨he,mem_insert_of_mem (mem_singleton_self _)⟩⟩
    have hP := card_pos.mpr ⟨e,hY⟩
    have hUnion : e ∈ B0H8Inc G x ∪ B0H8Inc G y := mem_union_left _ (mem_inter.mp hY).1
    have hS := card_union_add_card_inter (B0H8Inc G x) (B0H8Inc G y)
    rw [hIeq,card_erase_of_mem hUnion]
    omega
  have hIJ : I.card + J.card = 7 := by
    have hPart := card_filter_add_card_filter_not (s := G.erase e) (p := fun g => Disjoint g e)
    rw [card_erase_of_mem he,hGc] at hPart
    change J.card + I.card = 7 at hPart
    omega
  have hCe : C e = 15 := by
    change (N.filter (e ⊆ ·)).card = 15
    have H : N.filter (e ⊆ ·) = N := filter_true_of_mem fun _ hu => (mem_filter.mp hu).2
    rwa [H]
  by_contra H
  have hLow (U : B0SmallSet) (hU : U ∈ N) : 3 ≤ (G.filter (· ⊆ U)).card := by
    obtain ⟨hU4,heU⟩ := mem_filter.mp hU
    have hPos : 0 < (G.filter (· ⊆ U)).card := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,heU⟩⟩
    have h₁ : (G.filter (· ⊆ U)).card ≠ 1 := fun h => H ⟨U,hU4,Or.inl h⟩
    have h₂ : (G.filter (· ⊆ U)).card ≠ 2 := fun h => H ⟨U,hU4,Or.inr h⟩
    omega
  have hSum : (∑ U ∈ N, (G.filter (· ⊆ U)).card) = ∑ g ∈ G, C g := by
    simp only [C,card_eq_sum_ones,sum_filter]
    exact sum_comm
  have hRem : (∑ g ∈ G.erase e, C g) = J.card + 5 * I.card := by
    calc
      _ = ∑ g ∈ G.erase e, if Disjoint g e then 1 else 5 := by
        apply sum_congr rfl
        intro g hg
        exact hNC g (mem_of_mem_erase hg) (mem_erase.mp hg).1
      _ = J.card + 5 * I.card := by
        have hPart : J ∪ I = G.erase e := by
          ext g
          simp [I,J,← and_or_left,em]
        have hDis : Disjoint J I := disjoint_left.mpr fun g hJ hI => (mem_filter.mp hI).2 (mem_filter.mp hJ).2
        rw [← hPart,sum_union hDis]
        have hJ (g : B0SmallSet) (hg : g ∈ J) : (if Disjoint g e then (1 : ℕ) else 5) = 1 :=
          ite_eq_left (mem_filter.mp hg).2
        have hI' (g : B0SmallSet) (hg : g ∈ I) : (if Disjoint g e then (1 : ℕ) else 5) = 5 :=
          ite_eq_right (mem_filter.mp hg).2
        rw [sum_const_nat hJ,sum_const_nat hI',mul_one,Nat.mul_comm I.card 5]
  have hSumLow := sum_le_sum hLow
  rw [sum_const_nat (fun _ _ => rfl),hN,hSum,← sum_erase_add _ _ he,hRem,hCe] at hSumLow
  omega

#print axioms B0H8_blue_only

end EFLF3.WeakCut
