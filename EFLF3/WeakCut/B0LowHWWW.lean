module

public import EFLF3.WeakCut.B0FanoLines

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- Linearity bounds the intersection of distinct lines drawn from any old bin. -/
theorem Pack.card_inter_le_one_of_byACard (P : Pack) (c : Cut) {i j : ℕ}
    {e f : Triple} (he : e ∈ P.byACard c i) (hf : f ∈ P.byACard c j) (hn : e ≠ f) :
    (e ∩ f).card ≤ 1 := P.linear ⟨e,(mem_filter.mp he).1⟩ ⟨f,(mem_filter.mp hf).1⟩ (by simpa using hn)

/-- For a WWW T and exterior x, the WWW cost is the number of other WWW
through x meeting T. Each such line gives exactly one WWW-owned pair to T. -/
theorem Pack.retainWWW_insert_WWW (P : Pack) (c : Cut) {T : Triple}
    (hT : T ∈ P.byACard c 0) {x : Point} (hx : x ∉ T) :
    P.retainWWW c (insert x T) = (P.byACard c 0).filter
      fun e => x ∈ e ∧ (e ∩ T).card = 1 := by
  classical
  ext e
  simp only [Pack.retainWWW,mem_filter]
  apply and_congr_right
  intro he
  by_cases hEq : e = T
  · subst e
    have h3 : T.card = 3 := P.card_each ⟨T,(mem_filter.mp hT).1⟩
    simp [h3,hx]
  · have hLe := P.card_inter_le_one_of_byACard c he hT hEq
    by_cases hxe : x ∈ e
    · have hI : e ∩ insert x T = insert x (e ∩ T) := by
        ext y
        by_cases h : y = x
        · subst y; simp [hxe]
        · simp [h]
      have hN : x ∉ e ∩ T := fun h => hx (mem_inter.mp h).2
      rw [hI,card_insert_of_notMem hN]
      simp only [hxe,true_and]
      omega
    · have hI : e ∩ insert x T = e ∩ T := by
        ext y
        by_cases h : y = x
        · subst y; simp [hxe]
        · simp [h]
      rw [hI]
      exact iff_of_false (by omega) (fun h => hxe h.1)

/-- Three WWW on eight points force a four-set of WWW contribution one. -/
theorem Pack.exists_enterFour_retainWWW_one_of_q_three (P : Pack) (c : Cut)
    (hq : P.q c = 3) : ∃ U ⊆ c.W, U.card = 4 ∧ (P.retainWWW c U).card = 1 := by
  classical
  let Q := P.byACard c 0
  have hQ : Q.card = 3 := hq
  have qsize (e : Triple) (he : e ∈ Q) : e.card = 3 := P.card_each ⟨e,(mem_filter.mp he).1⟩
  have hMeet : ∃ T ∈ Q, ∃ V ∈ Q, T ≠ V ∧ (V ∩ T).card = 1 := by
    by_contra H
    have hD : (↑Q : Set Triple).PairwiseDisjoint id := by
      intro T hT V hV hne
      change T ∈ Q at hT
      change V ∈ Q at hV
      have h₀ : (V ∩ T).card ≤ 1 := P.card_inter_le_one_of_byACard c hV hT hne.symm
      have h₁ : (V ∩ T).card ≠ 1 := fun J => H ⟨T,hT,V,hV,hne,J⟩
      exact (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega : (V ∩ T).card = 0))).symm
    have hSub : Q.biUnion id ⊆ c.W := by
      intro x hx
      obtain ⟨T,hT,hxT⟩ := mem_biUnion.mp hx
      exact P.WWW_subset_W c hT hxT
    have h := card_le_card hSub
    rw [card_biUnion hD] at h
    change (∑ e ∈ Q, e.card) ≤ c.W.card at h
    rw [sum_const_nat qsize,hQ,c.card_W] at h
    omega
  obtain ⟨T,hT,V,hV,hTV,hI⟩ := hMeet
  have hRest : (Q \ {T,V}).card = 1 := by
    have hS : ({T,V} : Finset Triple) ⊆ Q := insert_subset_iff.mpr ⟨hT,singleton_subset_iff.mpr hV⟩
    rw [card_sdiff_of_subset hS,hQ,card_pair hTV]
  obtain ⟨Z,hZ⟩ := card_eq_one.mp hRest
  have hZ' : Z ∈ Q \ {T,V} := hZ.symm ▸ mem_singleton_self Z
  obtain ⟨hZQ,hZn⟩ := mem_sdiff.mp hZ'
  have hZV : Z ≠ V := fun h => hZn (by simp [h])
  have hVL : (V ∩ Z).card ≤ 1 := P.card_inter_le_one_of_byACard c hV hZQ hZV.symm
  have hDiff : (V \ T).card = 2 := by
    have h := card_inter_add_card_sdiff V T
    rw [qsize V hV,hI] at h
    omega
  have hOut : ¬ (V \ T) ⊆ Z := by
    intro H
    have hs : V \ T ⊆ V ∩ Z := fun _ hx => mem_inter.mpr ⟨(mem_sdiff.mp hx).1,H hx⟩
    have hc := card_le_card hs
    omega
  obtain ⟨x,hx⟩ := sdiff_nonempty.mpr hOut
  obtain ⟨hxVT,hxZ⟩ := mem_sdiff.mp hx
  obtain ⟨hxV,hxT⟩ := mem_sdiff.mp hxVT
  have hxW := P.WWW_subset_W c hV hxV
  refine ⟨insert x T,insert_subset_iff.mpr ⟨hxW,P.WWW_subset_W c hT⟩,?_,?_⟩
  · rw [card_insert_of_notMem hxT,qsize T hT]
  · rw [P.retainWWW_insert_WWW c hT hxT]
    have hE : Q.filter (fun e => x ∈ e ∧ (e ∩ T).card = 1) = {V} := by
      ext e
      simp only [mem_filter,mem_singleton]
      constructor
      · intro ⟨he,hxe,_⟩
        by_contra heV
        have heT : e ≠ T := fun h => hxT (h ▸ hxe)
        have hd : e ∈ Q \ {T,V} := mem_sdiff.mpr ⟨he,by simp [heT,heV]⟩
        rw [hZ] at hd
        exact hxZ (mem_singleton.mp hd ▸ hxe)
      · rintro rfl
        exact ⟨hV,hxV,hI⟩
    change (Q.filter _).card = 1
    rw [hE,card_singleton]

/-- Turn off an old AWW by giving its anchor the membership bit
indicated by whether two of its W points enter (also safe for zero). -/
theorem Pack.neutral_anchor_mark (P : Pack) (c : Cut) {S U e : Finset Point}
    (hS : S ∈ P.byACard c 3) (_he : e ∈ P.byACard c 1) {a : Point}
    (ha : e ∩ c.A = {a}) (hbit : a ∈ S ↔ (e ∩ U).card = 2) :
    e ∉ P.retainRed c S U ∪ P.retainBlue c S U := by
  have hSA := P.pureAAASubset c hS
  have hEq : e ∩ S = ({a} : Finset Point) ∩ S := by
    rw [← ha]
    ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨⟨h.1,hSA h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  intro H
  rcases mem_union.mp H with hRed | hBlue
  · obtain ⟨_,hc,hU⟩ := mem_filter.mp hRed
    have hN : a ∉ S := fun H => by have := hbit.mp H; omega
    have h0 : ({a} : Finset Point) ∩ S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hh := mem_inter.mp hx
      exact hN (mem_singleton.mp hh.1 ▸ hh.2)
    rw [hEq,h0,card_empty] at hc
    omega
  · obtain ⟨_,hc,hU⟩ := mem_filter.mp hBlue
    have hY := hbit.mpr hU
    have h0 := inter_eq_left.mpr (singleton_subset_iff.mpr hY)
    rw [hEq,h0,card_singleton] at hc
    omega

#print axioms Pack.retainWWW_insert_WWW
#print axioms Pack.exists_enterFour_retainWWW_one_of_q_three
#print axioms Pack.neutral_anchor_mark

end EFLF3.WeakCut
