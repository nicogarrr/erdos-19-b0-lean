module

public import EFLF3.WeakCut.Z0D3Mean
public import EFLF3.WeakCut.Z0D3Profiles
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace EFLF3.WeakCut

open Finset BigOperators

/-- Intersection-graph adjacency on the triple family, with no loops. -/
def Pack.near (P : Pack) (T : Triple) : Finset Triple :=
  P.triples.filter (fun X => X ≠ T ∧ (X ∩ T).Nonempty)

def Pack.far (P : Pack) (T : Triple) : Finset Triple :=
  P.triples.filter (fun X => Disjoint X T)

def Pack.iDegree (P : Pack) (T : Triple) : ℕ := (P.near T).card

def Pack.bridges (P : Pack) (T U : Triple) : ℕ := ((P.near T) ∩ (P.near U)).card

def Pack.mates (P : Pack) (T : Triple) (v : Point) : Finset Triple := (P.star v).erase T

lemma Pack.near_symm (P : Pack) {T X : Triple} (hT : T ∈ P.triples) :
    X ∈ P.near T → T ∈ P.near X := by
  intro h
  obtain ⟨_, hne, hi⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨hT, hne.symm, inter_comm X T ▸ hi⟩

lemma Pack.mem_mates (P : Pack) {T X : Triple} {v : Point} :
    X ∈ P.mates T v ↔ X ∈ P.triples ∧ X ≠ T ∧ v ∈ X := by
  simp only [Pack.mates, Pack.star, mem_erase, mem_filter]
  tauto

lemma Pack.card_mates (P : Pack) {T : Triple} {v : Point} (hT : T ∈ P.triples) (hv : v ∈ T) :
    (P.mates T v).card = P.degree v - 1 := by
  rw [Pack.mates, card_erase_of_mem (show T ∈ P.star v from mem_filter.mpr ⟨hT,hv⟩)]
  rfl

lemma Pack.mates_in_near (P : Pack) {T : Triple} {v : Point} (hv : v ∈ T) :
    P.mates T v ⊆ P.near T := by
  intro X hX
  obtain ⟨hX,hne,hvX⟩ := P.mem_mates.mp hX
  exact mem_filter.mpr ⟨hX,hne,⟨v,mem_inter.mpr ⟨hvX,hv⟩⟩⟩

lemma Pack.near_eq_biUnion_mates (P : Pack) (T : Triple) :
    P.near T = T.biUnion (P.mates T) := by
  ext X
  constructor
  · intro h
    obtain ⟨hX,hne,v,hv⟩ := mem_filter.mp h
    exact mem_biUnion.mpr ⟨v,(mem_inter.mp hv).2,P.mem_mates.mpr ⟨hX,hne,(mem_inter.mp hv).1⟩⟩
  · intro h
    obtain ⟨v,hv,hX⟩ := mem_biUnion.mp h
    exact P.mates_in_near hv hX

lemma Pack.mates_disjoint (P : Pack) {T : Triple} (hT : T ∈ P.triples) :
    (↑T : Set Point).PairwiseDisjoint (P.mates T) := by
  rw [pairwiseDisjoint_iff]
  rintro a ha b hb ⟨X,hX⟩
  by_contra hne
  have hA := P.mem_mates.mp (mem_inter.mp hX).1
  have hB := P.mem_mates.mp (mem_inter.mp hX).2
  exact hA.2.1 (P.owner_unique hA.1 hT (q := {a,b}) (by simp [hne])
    (insert_subset hA.2.2 (singleton_subset_iff.mpr hB.2.2))
    (insert_subset ha (singleton_subset_iff.mpr hb)))

lemma Pack.iDegree_sum (P : Pack) {T : Triple} (hT : T ∈ P.triples) :
    P.iDegree T = ∑ v ∈ T, (P.degree v - 1) := by
  rw [Pack.iDegree, P.near_eq_biUnion_mates, card_biUnion (P.mates_disjoint hT)]
  apply sum_congr rfl
  intro v hv
  exact P.card_mates hT hv

lemma Pack.iDegree_le_six (P : Pack) (hd : P.d = 3) {T : Triple} (hT : T ∈ P.triples) :
    P.iDegree T ≤ 6 := by
  rw [P.iDegree_sum hT]
  calc
    _ ≤ ∑ _v ∈ T, (2 : ℕ) := sum_le_sum fun v _ => by have h := P.degree_le_d v; omega
    _ = 6 := by simp [P.triple_card hT]

lemma Pack.near_far_split (P : Pack) {T : Triple} (hT : T ∈ P.triples) :
    P.near T ∪ P.far T = P.triples.erase T := by
  ext X
  have hTN : T.Nonempty := card_pos.mp (by rw [P.triple_card hT]; decide)
  by_cases he : X = T
  · subst X
    simp [Pack.near, Pack.far, hTN.ne_empty]
  · by_cases hh : Disjoint X T
    · simp only [Pack.near, Pack.far, mem_union, mem_filter, mem_erase, he, hh, ne_eq, not_false_eq_true, true_and, and_true]
      tauto
    · have hI : (X ∩ T).Nonempty := by
        rw [not_disjoint_iff_nonempty_inter] at hh
        exact hh
      simp [Pack.near, Pack.far, he, hh, hI]

lemma Pack.near_far_disjoint (P : Pack) (T : Triple) : Disjoint (P.near T) (P.far T) := by
  apply disjoint_left.mpr
  intro X hN hD
  obtain ⟨v,hv⟩ := (mem_filter.mp hN).2.2
  exact disjoint_left.mp (mem_filter.mp hD).2 (mem_inter.mp hv).1 (mem_inter.mp hv).2

lemma Pack.card_far_add_degree (P : Pack) {T : Triple} (hT : T ∈ P.triples) :
    (P.far T).card + P.iDegree T = 12 := by
  have hh := card_union_of_disjoint (P.near_far_disjoint T)
  rw [P.near_far_split hT, card_erase_of_mem hT, P.card_triples] at hh
  change 13-1 = P.iDegree T + _ at hh
  omega

private lemma Pack.far_symm (P : Pack) {T U : Triple} (hT : T ∈ P.triples)
    (h : U ∈ P.far T) : T ∈ P.far U :=
  mem_filter.mpr ⟨hT,(mem_filter.mp h).2.symm⟩

lemma Pack.exists_third_far (P : Pack) {T U : Triple} (hT : T ∈ P.triples)
    (hU : U ∈ P.far T) (hdeg : P.iDegree T + P.iDegree U ≤ 10) :
    ∃ V, V ∈ P.far T ∧ V ∈ P.far U := by
  have hUt := (mem_filter.mp hU).1
  have hUT := P.far_symm hT hU
  have hne : T ≠ U := by
    intro h
    subst U
    have hTN : T.Nonempty := card_pos.mp (by rw [P.triple_card hT]; decide)
    exact hTN.ne_empty (disjoint_self.mp (mem_filter.mp hU).2)
  have hnot (X : Triple) (hX : X ∈ P.triples) : X ∉ P.far X := by
    intro hh
    have hXn : X.Nonempty := card_pos.mp (by rw [P.triple_card hX]; decide)
    exact hXn.ne_empty (disjoint_self.mp (mem_filter.mp hh).2)
  have hsub : (P.far T).erase U ∪ (P.far U).erase T ⊆ (P.triples.erase T).erase U := by
    intro V hV
    rcases mem_union.mp hV with h | h
    · exact mem_erase.mpr ⟨(mem_erase.mp h).1, mem_erase.mpr
        ⟨fun he => hnot T hT (he ▸ (mem_erase.mp h).2), (mem_filter.mp (mem_erase.mp h).2).1⟩⟩
    · exact mem_erase.mpr ⟨fun he => hnot U hUt (he ▸ (mem_erase.mp h).2), mem_erase.mpr
        ⟨(mem_erase.mp h).1, (mem_filter.mp (mem_erase.mp h).2).1⟩⟩
  by_contra! hn
  have hd : Disjoint ((P.far T).erase U) ((P.far U).erase T) := disjoint_left.mpr
    fun V h1 h2 => hn V (mem_erase.mp h1).2 (mem_erase.mp h2).2
  have hh := card_le_card hsub
  rw [card_union_of_disjoint hd, card_erase_of_mem hU, card_erase_of_mem hUT,
    card_erase_of_mem (mem_erase.mpr ⟨hne.symm,hUt⟩), card_erase_of_mem hT, P.card_triples] at hh
  have h1 := P.card_far_add_degree hT
  have h2 := P.card_far_add_degree hUt
  have h1' := card_pos.mpr ⟨U,hU⟩
  have h2' := card_pos.mpr ⟨T,hUT⟩
  omega

lemma Pack.sum_bridges (P : Pack) {T : Triple} {F : Finset Triple} (hF : F ⊆ P.triples) :
    ∑ U ∈ F, P.bridges T U = ∑ X ∈ P.near T, ((P.near X) ∩ F).card := by
  have hEq (a b : Finset Triple) : (a ∩ b).card = ∑ x ∈ a, if x ∈ b then 1 else 0 := by
    rw [← sum_filter]
    simp [filter_mem_eq_inter]
  simp_rw [Pack.bridges, hEq (P.near T)]
  rw [sum_comm]
  apply sum_congr rfl
  intro X hX
  rw [inter_comm (P.near X) F, hEq F]
  apply sum_congr rfl
  intro U hU
  have hiff : X ∈ P.near U ↔ U ∈ P.near X :=
    ⟨P.near_symm (hF hU), P.near_symm (mem_filter.mp hX).1⟩
  simp [hiff]

lemma Pack.bridge_and_internal_bound (P : Pack) {T X : Triple} (hT : T ∈ P.triples)
    (hX : X ∈ P.near T) :
    ((P.near X) ∩ P.far T).card + P.bridges T X + 1 ≤ P.iDegree X := by
  let A := P.near X ∩ P.far T
  let B := P.near X ∩ P.near T
  have hab : Disjoint A B := disjoint_left.mpr fun y ha hb =>
    disjoint_left.mp (P.near_far_disjoint T) (mem_inter.mp hb).2 (mem_inter.mp ha).2
  have hn : T ∉ A ∪ B := by
    intro h
    rcases mem_union.mp h with h | h
    · have hd := (mem_filter.mp (mem_inter.mp h).2).2
      have ht : T.Nonempty := card_pos.mp (by rw [P.triple_card hT]; decide)
      exact ht.ne_empty (disjoint_self.mp hd)
    · exact (mem_filter.mp (mem_inter.mp h).2).2.1 rfl
  have hs : insert T (A ∪ B) ⊆ P.near X := insert_subset (P.near_symm hT hX)
    (union_subset inter_subset_left inter_subset_left)
  have hh := card_le_card hs
  rw [card_insert_of_notMem hn, card_union_of_disjoint hab] at hh
  simpa only [A,B,Pack.bridges,Pack.iDegree,inter_comm (P.near X) (P.near T)] using hh

end EFLF3.WeakCut
