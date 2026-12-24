module

public import EFLF3.WeakCut.B0CenteredMarks

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- A finite family of four-sets certifies a signed-graph exit. Every tested
cut crosses the same positive number t≤2 of red edges. A nonred pair lies
in at most m tested cuts. If there are fewer possible blue incidences than
all tested cuts would need to reach cost three, one tested cut is an exit. -/
theorem signedCost_of_cut_certificate {W : Finset Point} {R B C : Finset (Finset Point)}
    {t m : ℕ} (hB : B ⊆ W.powersetCard 2) (hRB : Disjoint R B)
    (hC : C ⊆ W.powersetCard 4) (ht : 0 < t) (ht' : t ≤ 2)
    (hRed : ∀ U ∈ C, (R.filter fun e => (e ∩ U).card = 1).card = t)
    (hCap : ∀ e ∈ W.powersetCard 2, e ∉ R → (C.filter (e ⊆ ·)).card ≤ m)
    (hSlack : B.card * m < C.card * (3-t)) :
    ∃ U ∈ W.powersetCard 4, signedCost R B U = 1 ∨ signedCost R B U = 2 := by
  classical
  by_contra H
  have hl : C.card * (3-t) ≤ ∑ U ∈ C, (B.filter (· ⊆ U)).card := by
    rw [← sum_const_nat (m := 3-t) (s := C) (f := fun _ => 3-t) (fun _ _ => rfl)]
    apply sum_le_sum
    intro U hU
    have hCost : 3 ≤ signedCost R B U := by
      have heq := hRed U hU
      have h₁ : signedCost R B U ≠ 1 := fun J => H ⟨U,hC hU,Or.inl J⟩
      have h₂ : signedCost R B U ≠ 2 := fun J => H ⟨U,hC hU,Or.inr J⟩
      unfold signedCost at *
      omega
    unfold signedCost at hCost
    rw [hRed U hU] at hCost
    omega
  have hd : (∑ U ∈ C, (B.filter (· ⊆ U)).card) = ∑ e ∈ B, (C.filter (e ⊆ ·)).card := by
    simp only [card_eq_sum_ones,sum_filter]
    exact sum_comm
  have hu : (∑ e ∈ B, (C.filter (e ⊆ ·)).card) ≤ B.card * m := by
    rw [← sum_const_nat (m := m) (s := B) (f := fun _ => m) (fun _ _ => rfl)]
    exact sum_le_sum fun e he => hCap e (hB he) (fun hr => disjoint_left.mp hRB hr he)
  omega

#print axioms signedCost_of_cut_certificate

end EFLF3.WeakCut
