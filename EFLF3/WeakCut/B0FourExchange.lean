module

public import EFLF3.WeakCut.B0AnalyticPartition
public import Mathlib.Data.Finset.Lattice.Lemmas

@[expose] public section

namespace EFLF3.WeakCut
open Finset

private theorem Cut.disjoint_parts_subset (c : Cut) {S U : Finset Point}
    (hS : S ⊆ c.A) (hU : U ⊆ c.W) : Disjoint S U := by
  apply disjoint_left.mpr
  intro x hx hxu
  exact (mem_sdiff.mp (hU hxu)).2 (hS hx)

/-- The literal four-exchange cut retaining a specified triple on A. -/
def Cut.retainAndEnter (c : Cut) (S U : Finset Point)
    (hS : S ⊆ c.A) (hU : U ⊆ c.W) (h3 : S.card = 3) (h4 : U.card = 4) : Cut :=
  ⟨S ∪ U, by rw [card_union_of_disjoint (c.disjoint_parts_subset hS hU), h3, h4]⟩

theorem Pack.pureAAASubset (P : Pack) (c : Cut) {e : Triple}
    (he : e ∈ P.byACard c 3) : e ⊆ c.A := by
  have h3 : e.card = 3 := P.card_each ⟨e,(mem_filter.mp he).1⟩
  have ha : (e ∩ c.A).card = 3 := (mem_filter.mp he).2
  have hEq : e ∩ c.A = e := eq_of_subset_of_card_le inter_subset_left (by omega)
  intro x hx
  exact (mem_inter.mp (hEq.symm ▸ hx)).2

/-- The part of the new AAW bin contributed by old WWW triples. -/
def Pack.retainWWW (P : Pack) (c : Cut) (U : Finset Point) : Finset Triple :=
  (P.byACard c 0).filter fun e => (e ∩ U).card = 2

/-- AWW with retained anchor and exactly one W endpoint entering. -/
def Pack.retainRed (P : Pack) (c : Cut) (S U : Finset Point) : Finset Triple :=
  (P.byACard c 1).filter fun e => (e ∩ S).card = 1 ∧ (e ∩ U).card = 1

/-- AWW with removed anchor and both W endpoints entering. -/
def Pack.retainBlue (P : Pack) (c : Cut) (S U : Finset Point) : Finset Triple :=
  (P.byACard c 1).filter fun e => (e ∩ S).card = 0 ∧ (e ∩ U).card = 2

/-- Exact red/blue/WWW accounting for the method used by most of the B0
analytic slices. This proves no existence of a witness four-set on its own. -/
theorem Pack.r_retainAAA_enterFour (P : Pack) (c : Cut) (S U : Finset Point)
    (hr : P.r c = 0) (hS : S ∈ P.byACard c 3) (hU : U ⊆ c.W) (h4 : U.card = 4) :
    P.r (c.retainAndEnter S U (P.pureAAASubset c hS) hU
      (P.card_each ⟨S,(mem_filter.mp hS).1⟩) h4) =
      (P.retainWWW c U).card + (P.retainRed c S U).card + (P.retainBlue c S U).card := by
  let d := c.retainAndEnter S U (P.pureAAASubset c hS) hU
    (P.card_each ⟨S,(mem_filter.mp hS).1⟩) h4
  let C := P.retainWWW c U
  let R := P.retainRed c S U
  let B := P.retainBlue c S U
  have hSub := P.pureAAASubset c hS
  have hd : d.A = S ∪ U := rfl
  have hInter (e : Triple) : (e ∩ d.A).card = (e ∩ S).card + (e ∩ U).card := by
    rw [hd, inter_union_distrib_left]
    exact card_union_of_disjoint <| disjoint_left.mpr fun x hx hy =>
      disjoint_left.mp (c.disjoint_parts_subset hSub hU) (mem_inter.mp hx).2 (mem_inter.mp hy).2
  have hOld (e : Triple) : (e ∩ S).card ≤ (e ∩ c.A).card := by
    exact card_le_card fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,hSub (mem_inter.mp hx).2⟩
  have hKeep (e : Triple) (he : e ∈ P.byACard c 3) : (e ∩ d.A).card ≠ 2 := by
    rw [hInter]
    have heU : e ∩ U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact (mem_sdiff.mp (hU (mem_inter.mp hx).2)).2 (P.pureAAASubset c he (mem_inter.mp hx).1)
    rw [heU, card_empty, Nat.add_zero]
    by_cases hEq : e = S
    · subst e
      have h3 : S.card = 3 := P.card_each ⟨S,(mem_filter.mp hS).1⟩
      simp [h3]
    · have hl := P.linear ⟨e,(mem_filter.mp he).1⟩ ⟨S,(mem_filter.mp hS).1⟩ (by simpa using hEq)
      change (e ∩ S).card ≤ 1 at hl
      omega
  have hz : P.byACard c 2 = ∅ := by
    apply card_eq_zero.mp
    rw [← P.aaw_eq_byACard c]
    exact hr
  have heq : P.byACard d 2 = C ∪ R ∪ B := by
    ext e
    simp only [C,R,B,Pack.retainWWW,Pack.retainRed,Pack.retainBlue,Pack.byACard,mem_union,mem_filter]
    constructor
    · intro ⟨he,hnew⟩
      have h3 : e.card = 3 := P.card_each ⟨e,he⟩
      have hle := card_le_card (s:=e ∩ c.A) (t:=e) inter_subset_left
      have hne : (e ∩ c.A).card ≠ 2 := by
        intro h2
        have hm : e ∈ P.byACard c 2 := mem_filter.mpr ⟨he,h2⟩
        rw [hz] at hm
        exact notMem_empty _ hm
      have hne3 : (e ∩ c.A).card ≠ 3 := fun h => hKeep e (mem_filter.mpr ⟨he,h⟩) hnew
      rw [hInter] at hnew
      have hs := hOld e
      have hv : (e ∩ c.A).card = 0 ∨ (e ∩ c.A).card = 1 := by omega
      rcases hv with h0 | h1
      · exact Or.inl (Or.inl ⟨⟨he,h0⟩,by omega⟩)
      · by_cases hS0 : (e ∩ S).card = 0
        · exact Or.inr ⟨⟨he,h1⟩,hS0,by omega⟩
        · exact Or.inl (Or.inr ⟨⟨he,h1⟩,by omega,by omega⟩)
    · intro h
      rw [hInter]
      have hs := hOld e
      rcases h with (⟨⟨he,hA⟩,hW⟩ | ⟨⟨he,_⟩,hS,hU⟩) | ⟨⟨he,_⟩,hS,hU⟩
      all_goals exact ⟨he,by omega⟩
  have hCR : Disjoint C R := by
    apply disjoint_left.mpr
    intro e he hf
    have H : (e ∩ c.A).card = 0 := (mem_filter.mp (mem_filter.mp he).1).2
    have I : (e ∩ c.A).card = 1 := (mem_filter.mp (mem_filter.mp hf).1).2
    omega
  have hCB : Disjoint C B := by
    apply disjoint_left.mpr
    intro e he hf
    have H : (e ∩ c.A).card = 0 := (mem_filter.mp (mem_filter.mp he).1).2
    have I : (e ∩ c.A).card = 1 := (mem_filter.mp (mem_filter.mp hf).1).2
    omega
  have hRB : Disjoint R B := by
    apply disjoint_left.mpr
    intro e he hf
    have H : (e ∩ S).card = 1 := (mem_filter.mp he).2.1
    have I : (e ∩ S).card = 0 := (mem_filter.mp hf).2.1
    omega
  change (P.aaw d).card = C.card + R.card + B.card
  rw [P.aaw_eq_byACard d, heq, card_union_of_disjoint (disjoint_union_left.mpr ⟨hCB,hRB⟩),
    card_union_of_disjoint hCR]

#print axioms Pack.r_retainAAA_enterFour

end EFLF3.WeakCut
