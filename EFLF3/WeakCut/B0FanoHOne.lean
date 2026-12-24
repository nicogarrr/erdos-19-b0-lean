module

public import EFLF3.WeakCut.B0WWWNeighborhood

@[expose] public section
namespace EFLF3.WeakCut
open Finset

abbrev Pack.enteringMarks (P : Pack) (c : Cut) (S U : Finset Point) : Finset Triple :=
  P.retainRed c S U ∪ P.retainBlue c S U

theorem Pack.enteringMarks_subset (P : Pack) (c : Cut) (S U : Finset Point) :
    P.enteringMarks c S U ⊆ P.byACard c 1 := by
  intro e he
  rcases mem_union.mp he with H | H <;> exact (mem_filter.mp H).1

theorem Pack.card_enteringMarks (P : Pack) (c : Cut) (S U : Finset Point) :
    (P.enteringMarks c S U).card = (P.retainRed c S U).card + (P.retainBlue c S U).card := by
  apply card_union_of_disjoint
  exact disjoint_left.mpr fun _ hR hB =>
    Nat.one_ne_zero ((mem_filter.mp hR).2.1.symm.trans (mem_filter.mp hB).2.1)

theorem Pack.zeroToPositive_of_enteringCost (P : Pack) (c : Cut) (hr : P.r c = 0)
    {S U : Finset Point} (hS : S ∈ P.byACard c 3) (hU : U ⊆ c.W) (h4 : U.card = 4)
    (h₁ : 1 ≤ (P.retainWWW c U).card + (P.enteringMarks c S U).card)
    (h₂ : (P.retainWWW c U).card + (P.enteringMarks c S U).card ≤ 2) : P.B0Target := by
  let d := c.retainAndEnter S U (P.pureAAASubset c hS) hU
    (P.card_each ⟨S,(mem_filter.mp hS).1⟩) h4
  have hR := P.r_retainAAA_enterFour c S U hr hS hU h4
  change P.r d = _ at hR
  rw [P.card_enteringMarks] at h₁ h₂
  exact ⟨d,by omega⟩

theorem Pack.exists_retainAAA_neutral_one (P : Pack) (c : Cut) (hp : P.p c = 7)
    (U : Finset Point) {e : Triple} (he : e ∈ P.byACard c 1) :
    ∃ S ∈ P.byACard c 3, e ∉ P.enteringMarks c S U := by
  obtain ⟨a,ha⟩ := card_eq_one.mp (mem_filter.mp he).2
  have haA : a ∈ c.A := (mem_inter.mp (ha.symm ▸ mem_singleton_self a)).2
  obtain ⟨S,hS,hb⟩ := P.prescribe_AAA_point_of_p_seven c hp haA (decide ((e ∩ U).card = 2))
  exact ⟨S,hS,P.neutral_anchor_mark c hS he ha (by simpa using hb)⟩

theorem Pack.exists_retainAAA_markCost_le (P : Pack) (c : Cut) (hp : P.p c = 7)
    (U : Finset Point) : ∃ S ∈ P.byACard c 3, (P.enteringMarks c S U).card ≤ P.h c - 1 := by
  let M := P.byACard c 1
  have hp' : (P.byACard c 3).card = 7 := hp
  by_cases h : M.Nonempty
  · obtain ⟨e,he⟩ := h
    obtain ⟨S,hS,hN⟩ := P.exists_retainAAA_neutral_one c hp U he
    have hs : P.enteringMarks c S U ⊆ M.erase e := fun x hx =>
      mem_erase.mpr ⟨fun H => hN (H ▸ hx),P.enteringMarks_subset c S U hx⟩
    have hle := card_le_card hs
    rw [card_erase_of_mem he] at hle
    exact ⟨S,hS,hle⟩
  · obtain ⟨S,hS⟩ := card_pos.mp (show 0 < (P.byACard c 3).card by omega)
    have hle := card_le_card (P.enteringMarks_subset c S U)
    have h0 : M.card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    change (P.enteringMarks c S U).card ≤ M.card at hle
    exact ⟨S,hS,by omega⟩

theorem Pack.enterFour_of_WWW_insert (P : Pack) (c : Cut) {T : Triple}
    (hT : T ∈ P.byACard c 0) {x : Point} (hx : x ∈ c.W) (hxt : x ∉ T) :
    insert x T ⊆ c.W ∧ (insert x T).card = 4 :=
  ⟨insert_subset_iff.mpr ⟨hx,P.WWW_subset_W c hT⟩,
    by rw [card_insert_of_notMem hxt,P.card_each ⟨T,(mem_filter.mp hT).1⟩]⟩

/-- The h=0 and h=1 slices of pSevenLowH. -/
theorem Pack.zeroToPositive_of_p_seven_h_le_one (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 7) (hh : P.h c ≤ 1) : P.B0Target := by
  have ht := P.tally c
  obtain ⟨T,hT,x,hx,hxt,hW⟩ := P.exists_WWW_insert_cost_one_or_two c (by omega) (by omega)
  obtain ⟨hU,h4⟩ := P.enterFour_of_WWW_insert c hT hx hxt
  obtain ⟨S,hS,hM⟩ := P.exists_retainAAA_markCost_le c hp (insert x T)
  exact P.zeroToPositive_of_enteringCost c hr hS hU h4 (by omega) (by omega)

#print axioms Pack.zeroToPositive_of_p_seven_h_le_one

end EFLF3.WeakCut
