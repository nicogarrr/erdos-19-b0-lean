module

public import EFLF3.WeakCut.B0FanoHThree

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- With at least three WWW, there are two meeting WWW lines. -/
theorem Pack.exists_WWW_meet (P : Pack) (c : Cut) (hq : 3 ≤ P.q c) :
    ∃ T ∈ P.byACard c 0, ∃ V ∈ P.byACard c 0, T ≠ V ∧ (V ∩ T).card = 1 := by
  classical
  let Q := P.byACard c 0
  change 3 ≤ Q.card at hq
  by_contra H
  have hD : (↑Q : Set Triple).PairwiseDisjoint id := by
    intro T hT V hV hne
    change T ∈ Q at hT
    change V ∈ Q at hV
    have h₀ := P.card_inter_le_one_of_byACard c hV hT hne.symm
    have h₁ : (V ∩ T).card ≠ 1 := fun J => H ⟨T,hT,V,hV,hne,J⟩
    exact (disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp (by omega : (V ∩ T).card = 0))).symm
  have hSub : Q.biUnion id ⊆ c.W := by
    intro x hx
    obtain ⟨T,hT,hxT⟩ := mem_biUnion.mp hx
    exact P.WWW_subset_W c hT hxT
  have h := card_le_card hSub
  rw [card_biUnion hD] at h
  change (∑ e ∈ Q, e.card) ≤ c.W.card at h
  have hSize (e : Triple) (he : e ∈ Q) : e.card = 3 := P.card_each ⟨e,(mem_filter.mp he).1⟩
  rw [sum_const_nat hSize,c.card_W] at h
  omega

/-- The closed WWW adjacency relation. -/
def Pack.WWWNear (P : Pack) (c : Cut) (x y : Point) : Prop :=
  x = y ∨ ∃ e ∈ P.byACard c 0, x ∈ e ∧ y ∈ e

@[symm] theorem Pack.WWWNear.symm {P : Pack} {c : Cut} {x y : Point} :
    P.WWWNear c x y → P.WWWNear c y x := by
  rintro (h | ⟨e,he,hx,hy⟩)
  · exact Or.inl h.symm
  · exact Or.inr ⟨e,he,hy,hx⟩

/-- If no T+x cost is one or two, closed adjacency to a WWW line is uniform. -/
theorem Pack.WWWNear_uniform (P : Pack) (c : Cut)
    (H : ∀ T ∈ P.byACard c 0, ∀ x ∈ c.W, x ∉ T →
      (P.retainWWW c (insert x T)).card ≠ 1 ∧ (P.retainWWW c (insert x T)).card ≠ 2)
    {T : Triple} (hT : T ∈ P.byACard c 0) {x y z : Point}
    (hxW : x ∈ c.W) (hy : y ∈ T) (hz : z ∈ T) (Hxy : P.WWWNear c x y) : P.WWWNear c x z := by
  classical
  by_cases hxT : x ∈ T
  · exact Or.inr ⟨T,hT,hxT,hz⟩
  let F := P.retainWWW c (insert x T)
  let N := T.filter (fun a => P.WWWNear c x a)
  have hE : F = (P.byACard c 0).filter (fun e => x ∈ e ∧ (e ∩ T).card = 1) :=
    P.retainWWW_insert_WWW c hT hxT
  have hCard : N.card = F.card := by
    let f (e : Triple) := e ∩ T
    have hFE (e : Triple) (he : e ∈ F) : e ∈ P.byACard c 0 ∧ x ∈ e ∧ (e ∩ T).card = 1 :=
      mem_filter.mp (hE ▸ he)
    have hD : (↑F : Set Triple).PairwiseDisjoint f := by
      rw [pairwiseDisjoint_iff]
      rintro e he g hg ⟨a,hag⟩
      obtain ⟨heQ,hxe,_⟩ := hFE e he
      obtain ⟨hgQ,hxg,_⟩ := hFE g hg
      obtain ⟨hae,hag⟩ := mem_inter.mp hag
      have hne : x ≠ a := fun h => hxT (h ▸ (mem_inter.mp hae).2)
      exact P.owner_unique (mem_filter.mp heQ).1 (mem_filter.mp hgQ).1 (q := {x,a})
        (by rw [card_pair hne])
        (insert_subset_iff.mpr ⟨hxe,singleton_subset_iff.mpr (mem_inter.mp hae).1⟩)
        (insert_subset_iff.mpr ⟨hxg,singleton_subset_iff.mpr (mem_inter.mp hag).1⟩)
    have hU : N = F.biUnion f := by
      ext a
      constructor
      · intro ha
        obtain ⟨haT,H⟩ := mem_filter.mp ha
        rcases H with hEq | ⟨e,he,hxe,hae⟩
        · exact False.elim (hxT (hEq ▸ haT))
        have heT : e ≠ T := fun h => hxT (h ▸ hxe)
        have hLe := P.card_inter_le_one_of_byACard c he hT heT
        have hPos : 0 < (e ∩ T).card := card_pos.mpr ⟨a,mem_inter.mpr ⟨hae,haT⟩⟩
        have h₁ : (e ∩ T).card = 1 := by omega
        exact mem_biUnion.mpr ⟨e,hE.symm ▸ mem_filter.mpr ⟨he,hxe,h₁⟩,mem_inter.mpr ⟨hae,haT⟩⟩
      · intro ha
        obtain ⟨e,he,h⟩ := mem_biUnion.mp ha
        exact mem_filter.mpr ⟨(mem_inter.mp h).2,Or.inr ⟨e,(hFE e he).1,(hFE e he).2.1,(mem_inter.mp h).1⟩⟩
    rw [hU,card_biUnion hD,sum_const_nat (fun e he => (hFE e he).2.2),mul_one]
  have hLo : 0 < N.card := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,Hxy⟩⟩
  have h3 : T.card = 3 := P.card_each ⟨T,(mem_filter.mp hT).1⟩
  have hN : N ⊆ T := filter_subset _ _
  have hLe := card_le_card hN
  obtain ⟨h₁,h₂⟩ := H T hT x hxW hxT
  change F.card ≠ 1 at h₁
  change F.card ≠ 2 at h₂
  have hEq : N = T := eq_of_subset_of_card_le hN (by omega)
  exact (mem_filter.mp (hEq.symm ▸ hz)).2

/-- A family of at least three and at most six pair-linear WWW on eight
points has a four-set T+x of WWW cost one or two. -/
theorem Pack.exists_WWW_insert_cost_one_or_two (P : Pack) (c : Cut)
    (hLo : 3 ≤ P.q c) (hHi : P.q c ≤ 6) :
    ∃ T ∈ P.byACard c 0, ∃ x ∈ c.W, x ∉ T ∧
      ((P.retainWWW c (insert x T)).card = 1 ∨ (P.retainWWW c (insert x T)).card = 2) := by
  classical
  by_contra! H
  have hTrans {x a b : Point} (hxW : x ∈ c.W) (hxa : P.WWWNear c x a)
      (hab : P.WWWNear c a b) : P.WWWNear c x b := by
    rcases hab with rfl | ⟨e,he,ha,hb⟩
    · exact hxa
    · exact P.WWWNear_uniform c H he hxW ha hb hxa
  obtain ⟨T,hT,V,hV,_,hI⟩ := P.exists_WWW_meet c hLo
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (V ∩ T).card by omega)
  obtain ⟨haV,haT⟩ := mem_inter.mp ha
  let N := c.W.filter (P.WWWNear c a)
  let Q := P.byACard c 0
  have hQ : Q.card = P.q c := rfl
  have haW := P.WWW_subset_W c hT haT
  have haN : a ∈ N := mem_filter.mpr ⟨haW,Or.inl rfl⟩
  have hTV : T ∪ V ⊆ N := by
    intro b hb
    rcases mem_union.mp hb with h | h
    · exact mem_filter.mpr ⟨P.WWW_subset_W c hT h,Or.inr ⟨T,hT,haT,h⟩⟩
    · exact mem_filter.mpr ⟨P.WWW_subset_W c hV h,Or.inr ⟨V,hV,haV,h⟩⟩
  have hNm : 5 ≤ N.card := by
    have Hn := card_le_card hTV
    have h₁ := P.card_each ⟨T,(mem_filter.mp hT).1⟩
    have h₂ := P.card_each ⟨V,(mem_filter.mp hV).1⟩
    have h := card_union_add_card_inter T V
    rw [inter_comm T V,hI,h₁,h₂] at h
    omega
  have hNh : N.card ≤ 8 := by
    have h := card_filter_le (s := c.W) (p := P.WWWNear c a)
    rw [c.card_W] at h
    exact h
  have hExtend {e : Triple} (he : e ∈ Q) {b : Point} (hb : b ∈ e) (hbN : b ∈ N) : e ⊆ N := by
    intro z hz
    exact mem_filter.mpr ⟨P.WWW_subset_W c he hz,hTrans haW (mem_filter.mp hbN).2 (Or.inr ⟨e,he,hb,hz⟩)⟩
  have hOdd : ∃ j : ℕ, N.card = 2*j+1 := by
    let A := Q.filter (a ∈ ·)
    let f (e : Triple) := e.erase a
    have hAl (e : Triple) (he : e ∈ A) : e ∈ Q ∧ a ∈ e := mem_filter.mp he
    have hSize (e : Triple) (he : e ∈ A) : (f e).card = 2 := by
      rw [show f e = e.erase a from rfl,card_erase_of_mem (hAl e he).2,P.card_each ⟨e,(mem_filter.mp (hAl e he).1).1⟩]
    have hD : (↑A : Set Triple).PairwiseDisjoint f := by
      rw [pairwiseDisjoint_iff]
      rintro e he g hg ⟨x,hx⟩
      obtain ⟨hxE,hxG⟩ := mem_inter.mp hx
      have hne := (mem_erase.mp hxE).1
      exact P.owner_unique (mem_filter.mp (hAl e he).1).1 (mem_filter.mp (hAl g hg).1).1
        (q := {x,a}) (by rw [card_pair hne])
        (insert_subset_iff.mpr ⟨mem_of_mem_erase hxE,singleton_subset_iff.mpr (hAl e he).2⟩)
        (insert_subset_iff.mpr ⟨mem_of_mem_erase hxG,singleton_subset_iff.mpr (hAl g hg).2⟩)
    have hEq : N.erase a = A.biUnion f := by
      ext x
      constructor
      · intro hx
        obtain ⟨hne,hxN⟩ := mem_erase.mp hx
        rcases (mem_filter.mp hxN).2 with h | ⟨e,he,hae,hxe⟩
        · exact False.elim (hne h.symm)
        · exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,hae⟩,mem_erase.mpr ⟨hne,hxe⟩⟩
      · intro hx
        obtain ⟨e,he,hh⟩ := mem_biUnion.mp hx
        exact mem_erase.mpr ⟨(mem_erase.mp hh).1,hExtend (hAl e he).1 (hAl e he).2 haN (mem_of_mem_erase hh)⟩
    have h := congrArg Finset.card hEq
    rw [card_erase_of_mem haN,card_biUnion hD,sum_const_nat hSize] at h
    exact ⟨A.card,by omega⟩
  let F := Q.filter (· ⊆ N)
  let pairs : Triple → Finset Triple := powersetCard 2
  have hD : (↑F : Set Triple).PairwiseDisjoint pairs := by
    rw [pairwiseDisjoint_iff]
    rintro e he f hf ⟨p,hp⟩
    obtain ⟨hpE,hpF⟩ := mem_inter.mp hp
    obtain ⟨hpe,hpc⟩ := mem_powersetCard.mp hpE
    exact P.owner_unique (mem_filter.mp (mem_filter.mp he).1).1 (mem_filter.mp (mem_filter.mp hf).1).1
      (by omega) hpe (mem_powersetCard.mp hpF).1
  have hPairs : F.biUnion pairs = N.powersetCard 2 := by
    ext p
    constructor
    · intro hp
      obtain ⟨e,he,hpE⟩ := mem_biUnion.mp hp
      obtain ⟨hpe,hpc⟩ := mem_powersetCard.mp hpE
      exact mem_powersetCard.mpr ⟨hpe.trans (mem_filter.mp he).2,hpc⟩
    · intro hp
      obtain ⟨hpN,hpc⟩ := mem_powersetCard.mp hp
      obtain ⟨x,y,hne,rfl⟩ := card_eq_two.mp hpc
      have hxN : x ∈ N := hpN (mem_insert_self _ _)
      have hyN : y ∈ N := hpN (mem_insert_of_mem (mem_singleton_self _))
      have hxW := (mem_filter.mp hxN).1
      have h := hTrans hxW (Pack.WWWNear.symm (mem_filter.mp hxN).2) (mem_filter.mp hyN).2
      rcases h with h | ⟨e,he,hxe,hye⟩
      · exact False.elim (hne h)
      · exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,hExtend he hxe hxN⟩,
          mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨hxe,singleton_subset_iff.mpr hye⟩,hpc⟩⟩
  have hPC (e : Triple) (he : e ∈ F) : (pairs e).card = 3 := by
    have h3 := P.card_each ⟨e,(mem_filter.mp (mem_filter.mp he).1).1⟩
    simp [pairs,card_powersetCard,h3]
  have heq := congrArg Finset.card hPairs
  rw [card_biUnion hD,sum_const_nat hPC,card_powersetCard] at heq
  obtain ⟨j,hj⟩ := hOdd
  have hNval : N.card = 5 ∨ N.card = 7 := by omega
  have hFq : F.card ≤ Q.card := card_le_card (filter_subset (· ⊆ N) Q)
  rcases hNval with hh | hh
  · rw [hh] at heq
    rw [show Nat.choose 5 2 = 10 by decide] at heq
    omega
  · rw [hh] at heq
    rw [show Nat.choose 7 2 = 21 by decide] at heq
    omega

#print axioms Pack.exists_WWW_insert_cost_one_or_two

end EFLF3.WeakCut
