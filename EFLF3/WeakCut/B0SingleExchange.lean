module

public import EFLF3.WeakCut.ColourAssembly
public import Mathlib.Data.Finset.Lattice.Lemmas
public import Mathlib.Data.Finset.Basic

@[expose] public section

open Finset
namespace EFLF3.WeakCut

def Cut.singleExchange (c : Cut) {a w : Point}
    (ha : a ∈ c.A) (hw : w ∉ c.A) : Cut :=
  ⟨insert w (c.A.erase a), by
    rw [Finset.card_insert_of_notMem (fun h => hw (Finset.mem_of_mem_erase h)),
      Finset.card_erase_of_mem ha, c.card_A]⟩

/-- If the entering W point has no AWW incidence, the AAW count after a
single exchange from r=0 is exactly the AAA degree of the removed point. -/
theorem Pack.r_singleExchange_empty (P : Pack) (c : Cut) {a w : Point}
    (hr : P.r c = 0) (ha : a ∈ c.A) (hw : w ∉ c.A)
    (hempty : ∀ e ∈ P.byACard c 1, w ∉ e) :
    P.r (c.singleExchange ha hw) = P.pureARow c a := by
  have h2empty : P.byACard c 2 = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [← P.aaw_eq_byACard c]
    exact hr
  unfold Pack.r Pack.aawCount Pack.pureARow
  rw [P.aaw_eq_byACard]
  congr 1
  ext e
  simp only [Pack.byACard, mem_filter, and_assoc]
  refine and_congr_right fun he => ?_
  have hcard : e.card = 3 := P.card_each ⟨e, he⟩
  have hle : (e ∩ c.A).card ≤ 3 := hcard ▸ card_le_card inter_subset_left
  have hne : (e ∩ c.A).card ≠ 2 := by
    intro H
    have hm : e ∈ P.byACard c 2 := mem_filter.mpr ⟨he, H⟩
    rw [h2empty] at hm
    exact notMem_empty e hm
  have hsplit : (e ∩ c.A).card = 0 ∨ (e ∩ c.A).card = 1 ∨ (e ∩ c.A).card = 3 := by omega
  change (e ∩ insert w (c.A.erase a)).card = 2 ↔ _
  by_cases hwe : w ∈ e
  · rw [inter_insert_of_mem hwe, inter_erase,
      card_insert_of_notMem (by simp [hw])]
    have hnotthree : (e ∩ c.A).card ≠ 3 := by
      intro H
      have heq : e ∩ c.A = e := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact hw (mem_inter.mp (heq ▸ hwe)).2
    have hnotone : (e ∩ c.A).card ≠ 1 :=
      fun H => hempty e (mem_filter.mpr ⟨he, H⟩) hwe
    have hzero : (e ∩ c.A).card = 0 := by omega
    have hz : e ∩ c.A = ∅ := Finset.card_eq_zero.mp hzero
    simp [hz]
  · rw [inter_insert_of_notMem hwe, inter_erase]
    by_cases hae : a ∈ e
    · rw [card_erase_of_mem (mem_inter.mpr ⟨hae, ha⟩)]
      simp only [hae, and_true]
      omega
    · rw [erase_eq_of_notMem (fun h => hae (mem_inter.mp h).1)]
      simp [hae, hne]

/-- The geometric equality above plugs directly into the existential conclusion
of the B0 cut transition, under explicit local witness hypotheses. -/
theorem Pack.zeroToPositive_of_emptyColumn_smallDegree (P : Pack) (c : Cut)
    (hr : P.r c = 0) {a w : Point} (ha : a ∈ c.A) (hw : w ∉ c.A)
    (hempty : ∀ e ∈ P.byACard c 1, w ∉ e)
    (hdeg : P.pureARow c a = 1 ∨ P.pureARow c a = 2) :
    ∃ d : Cut, P.r d = 1 ∨ P.r d = 2 := by
  exact ⟨c.singleExchange ha hw, by rwa [P.r_singleExchange_empty c hr ha hw hempty]⟩

#print axioms Pack.r_singleExchange_empty
#print axioms Pack.zeroToPositive_of_emptyColumn_smallDegree

private theorem Pack.localDegree_bound (P : Pack) (F : Finset Triple) (S : Finset Point)
    (hF : F ⊆ P.triples) (hS : ∀ e ∈ F, e ⊆ S) {a : Point} (ha : a ∈ S) :
    2 * (F.filter (a ∈ ·)).card + 1 ≤ S.card := by
  let G := F.filter (a ∈ ·)
  let f (e : Triple) := e.erase a
  have hd : (↑G : Set Triple).PairwiseDisjoint f := by
    intro e he g hg hne
    change e ∈ G at he
    change g ∈ G at hg
    rcases mem_filter.mp he with ⟨heF, hea⟩
    rcases mem_filter.mp hg with ⟨hgF, hga⟩
    apply Finset.disjoint_left.mpr
    intro x hx hxx
    have hxa : x ≠ a := (mem_erase.mp hx).1
    have hsub : ({x,a} : Finset Point) ⊆ e ∩ g := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_inter.mpr ⟨mem_of_mem_erase hx, mem_of_mem_erase hxx⟩
      · exact mem_inter.mpr ⟨hea,hga⟩
    have hu := card_le_card hsub
    rw [card_pair hxa] at hu
    have hl := P.linear ⟨e, hF heF⟩ ⟨g, hF hgF⟩ (by simpa using hne)
    change (e ∩ g).card ≤ 1 at hl
    omega
  have hw (e : Triple) (he : e ∈ G) : (f e).card = 2 := by
    have h3 : e.card = 3 := P.card_each ⟨e, hF (mem_filter.mp he).1⟩
    exact (card_erase_of_mem (mem_filter.mp he).2).trans (by rw [h3])
  have hs : G.biUnion f ⊆ S.erase a := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨(mem_erase.mp hxe).1, hS e (mem_filter.mp he).1 (mem_of_mem_erase hxe)⟩
  have hb := card_le_card hs
  rw [card_biUnion hd, sum_const_nat hw, card_erase_of_mem ha] at hb
  change G.card * 2 ≤ S.card - 1 at hb
  have hp := card_pos.mpr ⟨a,ha⟩
  change 2 * G.card + 1 ≤ S.card
  omega

private theorem Pack.localDegree_sum (P : Pack) (F : Finset Triple) (S : Finset Point)
    (hF : F ⊆ P.triples) (hS : ∀ e ∈ F, e ⊆ S) :
    ∑ a ∈ S, (F.filter (a ∈ ·)).card = F.card * 3 := by
  calc
    ∑ a ∈ S, (F.filter (a ∈ ·)).card =
        ∑ a ∈ S, ∑ e ∈ F, if a ∈ e then (1 : ℕ) else 0 := by
          apply sum_congr rfl
          intro a _
          rw [card_eq_sum_ones, sum_filter]
    _ = ∑ e ∈ F, ∑ a ∈ S, if a ∈ e then (1 : ℕ) else 0 := sum_comm
    _ = F.card * 3 := by
      apply sum_const_nat
      intro e he
      have hEq : S.filter (· ∈ e) = e := by
        ext a
        simp only [mem_filter]
        exact ⟨And.right, fun h => ⟨hS e he h, h⟩⟩
      rw [← sum_filter, hEq, ← card_eq_sum_ones]
      exact P.card_each ⟨e,hF he⟩

/-- A small nonempty family of AAA triples has an A point of AAA degree 1 or 2. -/
theorem Pack.exists_small_pureARow (P : Pack) (c : Cut)
    (hp : 1 ≤ P.p c) (hple : P.p c ≤ 6) :
    ∃ a ∈ c.A, P.pureARow c a = 1 ∨ P.pureARow c a = 2 := by
  let F := P.byACard c 3
  let S := F.biUnion id
  have hF : F ⊆ P.triples := fun _ he => (mem_filter.mp he).1
  have heA (e : Triple) (he : e ∈ F) : e ⊆ c.A := by
    have hc : e.card = 3 := P.card_each ⟨e,hF he⟩
    have hc' := (mem_filter.mp he).2
    have heq : e ∩ c.A = e := eq_of_subset_of_card_le inter_subset_left (by omega)
    intro x hx
    exact (mem_inter.mp (heq.symm ▸ hx)).2
  have heS (e : Triple) (he : e ∈ F) : e ⊆ S := fun x hx => mem_biUnion.mpr ⟨e,he,hx⟩
  have hSA : S ⊆ c.A := by
    intro a ha
    obtain ⟨e,he,hae⟩ := mem_biUnion.mp ha
    exact heA e he hae
  by_contra H
  have hdeg (a : Point) (ha : a ∈ S) : (F.filter (a ∈ ·)).card = 3 := by
    have hb := P.localDegree_bound F c.A hF heA (hSA ha)
    rw [c.card_A] at hb
    obtain ⟨e,he,hae⟩ := mem_biUnion.mp ha
    have hpos : 0 < (F.filter (a ∈ ·)).card := card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hae⟩⟩
    have hn1 : (F.filter (a ∈ ·)).card ≠ 1 := fun hn => H ⟨a,hSA ha,Or.inl hn⟩
    have hn2 : (F.filter (a ∈ ·)).card ≠ 2 := fun hn => H ⟨a,hSA ha,Or.inr hn⟩
    omega
  have ht := P.localDegree_sum F S hF heS
  rw [sum_const_nat hdeg] at ht
  have hSle : S.card ≤ 6 := by
    change F.card ≤ 6 at hple
    omega
  have hSpos : 0 < S.card := by
    change 1 ≤ F.card at hp
    omega
  obtain ⟨a,ha⟩ := card_pos.mp hSpos
  have hb := P.localDegree_bound F S hF heS ha
  rw [hdeg a ha] at hb
  omega

/-- At most three AWW triples cannot meet the entire eight-point W side. -/
theorem Pack.exists_empty_wwColumn (P : Pack) (c : Cut) (hh : P.h c ≤ 3) :
    ∃ w ∉ c.A, ∀ e ∈ P.byACard c 1, w ∉ e := by
  let F := P.byACard c 1
  let f (e : Triple) := e ∩ c.W
  have hcard (e : Triple) (he : e ∈ F) : (f e).card ≤ 2 := by
    have ht := c.card_inter_A_add_W e
    have h3 : e.card = 3 := P.card_each ⟨e,(mem_filter.mp he).1⟩
    have h1 := (mem_filter.mp he).2
    change (e ∩ c.A).card = 1 at h1
    change (e ∩ c.W).card ≤ 2
    omega
  have hb := card_biUnion_le_card_mul F f 2 hcard
  change F.card ≤ 3 at hh
  have hn : ¬ c.W ⊆ F.biUnion f := by
    intro H
    have Hc := card_le_card H
    rw [c.card_W] at Hc
    omega
  obtain ⟨w,hw⟩ := sdiff_nonempty.mpr hn
  obtain ⟨hwW,hwU⟩ := mem_sdiff.mp hw
  have hwA : w ∉ c.A := (mem_sdiff.mp hwW).2
  refine ⟨w,hwA,fun e he hwe => hwU ?_⟩
  exact mem_biUnion.mpr ⟨e,he,mem_inter.mpr ⟨hwe,hwW⟩⟩

/-- Unconditional B0 for a nonempty family of at most six AAA, and h≤3. -/
theorem Pack.zeroToPositive_of_small_p_low_h (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : 1 ≤ P.p c) (hp' : P.p c ≤ 6) (hh : P.h c ≤ 3) :
    ∃ d : Cut, P.r d = 1 ∨ P.r d = 2 := by
  obtain ⟨a,ha,hd⟩ := P.exists_small_pureARow c hp hp'
  obtain ⟨w,hw,he⟩ := P.exists_empty_wwColumn c hh
  exact P.zeroToPositive_of_emptyColumn_smallDegree c hr ha hw he hd

#print axioms Pack.zeroToPositive_of_small_p_low_h


private theorem Pack.q_le_eight_for_B0 (P : Pack) (c : Cut) : P.q c ≤ 8 := by
  let F := P.byACard c 0
  have hF : F ⊆ P.triples := fun _ he => (mem_filter.mp he).1
  have heW (e : Triple) (he : e ∈ F) : e ⊆ c.W := by
    have h0 : (e ∩ c.A).card = 0 := (mem_filter.mp he).2
    have hz := card_eq_zero.mp h0
    intro x hx
    rw [Cut.W]
    refine mem_sdiff.mpr ⟨mem_univ _,fun ha => ?_⟩
    have hm := mem_inter.mpr ⟨hx,ha⟩
    rw [hz] at hm
    exact notMem_empty _ hm
  have hdeg (a : Point) (ha : a ∈ c.W) : (F.filter (a ∈ ·)).card ≤ 3 := by
    have hb := P.localDegree_bound F c.W hF heW ha
    rw [c.card_W] at hb
    omega
  have ht := P.localDegree_sum F c.W hF heW
  have hb : ∑ a ∈ c.W, (F.filter (a ∈ ·)).card ≤ ∑ _a ∈ c.W, (3 : ℕ) := sum_le_sum hdeg
  rw [sum_const_nat (fun _ _ => rfl), c.card_W, ht] at hb
  change F.card ≤ 8
  omega

/-- The low-h B0 side with p≤6: existence of both exchange points is proved,
with no explicit witness, bank, or other bridge assumption. -/
theorem Pack.zeroToPositive_of_p_le_six_h_le_three (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c ≤ 6) (hh : P.h c ≤ 3) :
    ∃ d : Cut, P.r d = 1 ∨ P.r d = 2 := by
  have hq := P.q_le_eight_for_B0 c
  have ht := P.tally c
  exact P.zeroToPositive_of_small_p_low_h c hr (by omega) hp hh

#print axioms Pack.zeroToPositive_of_p_le_six_h_le_three

end EFLF3.WeakCut
