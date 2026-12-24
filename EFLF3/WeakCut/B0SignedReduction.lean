module

public import EFLF3.WeakCut.B0FourExchange

@[expose] public section

namespace EFLF3.WeakCut
open Finset

private theorem Pack.pureARow_le_three_B0 (P : Pack) (c : Cut) (a : Point) :
    P.pureARow c a ≤ 3 := by
  let F := (P.byACard c 3).filter (a ∈ ·)
  by_cases ha : a ∈ c.A
  · let f (e : Triple) := e.erase a
    have hd : (↑F : Set Triple).PairwiseDisjoint f := by
      intro e he g hg hne
      change e ∈ F at he
      change g ∈ F at hg
      rcases mem_filter.mp he with ⟨heF,hea⟩
      rcases mem_filter.mp hg with ⟨hgF,hga⟩
      apply disjoint_left.mpr
      intro x hx hy
      have hxa := (mem_erase.mp hx).1
      have hsub : ({x,a} : Finset Point) ⊆ e ∩ g := by
        intro y h
        simp only [mem_insert, mem_singleton] at h
        rcases h with rfl | rfl
        · exact mem_inter.mpr ⟨mem_of_mem_erase hx,mem_of_mem_erase hy⟩
        · exact mem_inter.mpr ⟨hea,hga⟩
      have hc := card_le_card hsub
      rw [card_pair hxa] at hc
      have hl := P.linear ⟨e,(mem_filter.mp heF).1⟩ ⟨g,(mem_filter.mp hgF).1⟩ (by simpa using hne)
      change (e ∩ g).card ≤ 1 at hl
      omega
    have hs : F.biUnion f ⊆ c.A.erase a := by
      intro x hx
      obtain ⟨e,he,hh⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hh).1,
        P.pureAAASubset c (mem_filter.mp he).1 (mem_of_mem_erase hh)⟩
    have hf (e : Triple) (he : e ∈ F) : (f e).card = 2 := by
      have h3 : e.card = 3 := P.card_each ⟨e,(mem_filter.mp (mem_filter.mp he).1).1⟩
      exact (card_erase_of_mem (mem_filter.mp he).2).trans (by rw [h3])
    have hc := card_le_card hs
    rw [card_biUnion hd, sum_const_nat hf, card_erase_of_mem ha, c.card_A] at hc
    change F.card ≤ 3
    omega
  · have h0 : F = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      exact ha (P.pureAAASubset c (mem_filter.mp he).1 (mem_filter.mp he).2)
    change F.card ≤ 3
    simp [h0]

/-- Count the AWW whose A anchor is on the retained AAA. -/
def Pack.retainedMarks (P : Pack) (c : Cut) (S : Finset Point) : Finset Triple :=
  (P.byACard c 1).filter fun e => (e ∩ S).card = 1

private theorem Pack.retainedMarks_sum_le (P : Pack) (c : Cut) :
    ∑ S ∈ P.byACard c 3, (P.retainedMarks c S).card ≤ 3 * P.h c := by
  classical
  let F := P.byACard c 3
  let M := P.byACard c 1
  change ∑ S ∈ F, ((M.filter fun e => (e ∩ S).card = 1).card) ≤ 3 * M.card
  calc
    ∑ S ∈ F, ((M.filter fun e => (e ∩ S).card = 1).card) =
        ∑ S ∈ F, ∑ e ∈ M, if (e ∩ S).card = 1 then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro S _
      rw [card_eq_sum_ones, sum_filter]
    _ = ∑ e ∈ M, ∑ S ∈ F, if (e ∩ S).card = 1 then (1 : ℕ) else 0 := sum_comm
    _ ≤ ∑ _e ∈ M, (3 : ℕ) := by
      apply sum_le_sum
      intro e he
      have h1 : (e ∩ c.A).card = 1 := (mem_filter.mp he).2
      obtain ⟨a,ha⟩ := card_eq_one.mp h1
      have hEq : F.filter (fun S => (e ∩ S).card = 1) = F.filter (a ∈ ·) := by
        ext S
        simp only [mem_filter]
        refine and_congr_right fun hS => ?_
        have hSA := P.pureAAASubset c hS
        have heq : e ∩ S = ({a} : Finset Point) ∩ S := by
          ext x
          rw [← ha]
          simp only [mem_inter]
          exact ⟨fun h => ⟨⟨h.1,hSA h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
        rw [heq]
        by_cases haS : a ∈ S
        · simp [haS]
        · have hh : ({a} : Finset Point) ∩ S = ∅ := by
            apply eq_empty_iff_forall_notMem.mpr
            intro x hx
            have H : x = a := mem_singleton.mp (mem_inter.mp hx).1
            exact haS (H ▸ (mem_inter.mp hx).2)
          simp [hh,haS]
      rw [← sum_filter, ← card_eq_sum_ones, hEq]
      exact P.pureARow_le_three_B0 c a
    _ = 3 * M.card := by rw [sum_const_nat (fun _ _ => rfl), Nat.mul_comm]

/-- Quantitative, exact existence of a retained AAA with at most t marked
anchors when the sum-of-incidences bound excludes all choices >t. -/
theorem Pack.exists_retainAAA_le_marks (P : Pack) (c : Cut) {t : ℕ}
    (ht : 3 * P.h c < P.p c * (t + 1)) :
    ∃ S ∈ P.byACard c 3, (P.retainedMarks c S).card ≤ t := by
  classical
  by_contra H
  have hlow : ∀ S ∈ P.byACard c 3, t+1 ≤ (P.retainedMarks c S).card := by
    intro S hS
    exact Nat.succ_le_of_lt (Nat.lt_of_not_ge fun h => H ⟨S,hS,h⟩)
  have hg : ∑ S ∈ P.byACard c 3, (t+1) ≤ ∑ S ∈ P.byACard c 3, (P.retainedMarks c S).card :=
    sum_le_sum hlow
  rw [sum_const_nat (fun _ _ => rfl)] at hg
  have hu := P.retainedMarks_sum_le c
  change P.p c * (t+1) ≤ _ at hg
  omega

/-- Bound selectors used by the six large-p B0 analytical cases. -/
theorem Pack.retainMarks_largeP_bound (P : Pack) (c : Cut)
    (hp : P.p c = 6 ∨ P.p c = 7) :
    ((P.h c = 5 ∨ P.p c = 7 ∧ P.h c = 6) →
      ∃ S ∈ P.byACard c 3, (P.retainedMarks c S).card ≤ 2) ∧
    ((P.p c = 6 ∧ (P.h c = 6 ∨ P.h c = 7)) →
      ∃ S ∈ P.byACard c 3, (P.retainedMarks c S).card ≤ 3) := by
  constructor
  · intro hh
    apply P.exists_retainAAA_le_marks c
    rcases hp with hp | hp <;> rcases hh with hh | ⟨h₁,h₂⟩ <;> omega
  · intro ⟨h6,hh⟩
    apply P.exists_retainAAA_le_marks c
    omega

#print axioms Pack.exists_retainAAA_le_marks
#print axioms Pack.retainMarks_largeP_bound

end EFLF3.WeakCut
