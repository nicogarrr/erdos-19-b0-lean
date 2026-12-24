module

public import EFLF3.WeakCut.B0WWWTwoLabel

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- Seven pair-linear AAA lines cover all pairs in A. -/
theorem Pack.AAA_pair_cover_of_p_seven (P : Pack) (c : Cut) (hp : P.p c = 7) :
    (P.byACard c 3).biUnion (powersetCard 2) = c.A.powersetCard 2 := by
  classical
  let F := P.byACard c 3
  let f : Triple → Finset Triple := powersetCard 2
  have hm (e : Triple) (he : e ∈ F) : e ∈ P.triples := (mem_filter.mp he).1
  have hd : (↑F : Set Triple).PairwiseDisjoint f := by
    rw [pairwiseDisjoint_iff]
    rintro e he g hg ⟨q,hq⟩
    obtain ⟨hqe,hqg⟩ := mem_inter.mp hq
    have he' := mem_powersetCard.mp hqe
    have hg' := mem_powersetCard.mp hqg
    exact P.owner_unique (hm e he) (hm g hg) (le_of_eq he'.2.symm) he'.1 hg'.1
  have hs : F.biUnion f ⊆ c.A.powersetCard 2 := by
    intro q hq
    obtain ⟨e,he,hqe⟩ := mem_biUnion.mp hq
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hqe
    exact mem_powersetCard.mpr ⟨hsub.trans (P.pureAAASubset c he),hc⟩
  apply eq_of_subset_of_card_le hs
  have hpair (e : Triple) (he : e ∈ F) : (f e).card = 3 := by
    have h3 : e.card = 3 := P.card_each ⟨e,hm e he⟩
    simp [f,card_powersetCard,h3]
  change F.card = 7 at hp
  rw [card_biUnion hd,sum_const_nat hpair,hp,card_powersetCard,c.card_A]
  decide

/-- A full set of seven AAA lines includes a line through any specified
pair of distinct A vertices. -/
theorem Pack.exists_AAA_pair_of_p_seven (P : Pack) (c : Cut) (hp : P.p c = 7)
    {a b : Point} (ha : a ∈ c.A) (hb : b ∈ c.A) (hn : a ≠ b) :
    ∃ e ∈ P.byACard c 3, a ∈ e ∧ b ∈ e := by
  have hm : ({a,b} : Finset Point) ∈ c.A.powersetCard 2 := mem_powersetCard.mpr
    ⟨insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩,card_pair hn⟩
  rw [← P.AAA_pair_cover_of_p_seven c hp] at hm
  obtain ⟨e,he,hp'⟩ := mem_biUnion.mp hm
  have hs := (mem_powersetCard.mp hp').1
  exact ⟨e,he,hs (mem_insert_self _ _),hs (mem_insert_of_mem (mem_singleton_self _))⟩

/-- Each A vertex appears on exactly three of the seven AAA lines. -/
theorem Pack.pureARow_eq_three_of_p_seven (P : Pack) (c : Cut)
    (hp : P.p c = 7) {a : Point} (ha : a ∈ c.A) : P.pureARow c a = 3 := by
  classical
  let F := (P.byACard c 3).filter (a ∈ ·)
  let f (e : Triple) := e.erase a
  have hf (e : Triple) (he : e ∈ F) : (f e).card = 2 := by
    have h3 : e.card = 3 := P.card_each ⟨e,(mem_filter.mp (mem_filter.mp he).1).1⟩
    exact (card_erase_of_mem (mem_filter.mp he).2).trans (by rw [h3])
  have hd : (↑F : Set Triple).PairwiseDisjoint f := by
    rw [pairwiseDisjoint_iff]
    rintro e he g hg ⟨x,hx⟩
    obtain ⟨he',hae⟩ := mem_filter.mp he
    obtain ⟨hg',hag⟩ := mem_filter.mp hg
    obtain ⟨hxe,hxg⟩ := mem_inter.mp hx
    have hxa := (mem_erase.mp hxe).1
    refine P.owner_unique (mem_filter.mp he').1 (mem_filter.mp hg').1 (q := {x,a}) (by rw [card_pair hxa]) ?_ ?_
    · exact insert_subset_iff.mpr ⟨mem_of_mem_erase hxe,singleton_subset_iff.mpr hae⟩
    · exact insert_subset_iff.mpr ⟨mem_of_mem_erase hxg,singleton_subset_iff.mpr hag⟩
  have hs : F.biUnion f = c.A.erase a := by
    ext x
    constructor
    · intro hx
      obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxe).1,P.pureAAASubset c (mem_filter.mp he).1 (mem_of_mem_erase hxe)⟩
    · intro hx
      obtain ⟨hne,hxA⟩ := mem_erase.mp hx
      obtain ⟨e,he,hae,hxe⟩ := P.exists_AAA_pair_of_p_seven c hp ha hxA hne.symm
      exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨he,hae⟩,mem_erase.mpr ⟨hne,hxe⟩⟩
  have hc := congrArg Finset.card hs
  rw [card_biUnion hd,sum_const_nat hf,card_erase_of_mem ha,c.card_A] at hc
  change F.card = 3
  omega

/-- Specify either membership bit independently at two distinct A vertices
when choosing one of the seven AAA lines. -/
theorem Pack.prescribe_AAA_pair_of_p_seven (P : Pack) (c : Cut) (hp : P.p c = 7)
    {a b : Point} (ha : a ∈ c.A) (hb : b ∈ c.A) (hn : a ≠ b) (A B : Bool) :
    ∃ e ∈ P.byACard c 3, (a ∈ e ↔ A = true) ∧ (b ∈ e ↔ B = true) := by
  classical
  let F := P.byACard c 3
  let Fa := F.filter (a ∈ ·)
  let Fb := F.filter (b ∈ ·)
  have hFa : Fa.card = 3 := P.pureARow_eq_three_of_p_seven c hp ha
  have hFb : Fb.card = 3 := P.pureARow_eq_three_of_p_seven c hp hb
  have hFc : F.card = 7 := hp
  obtain ⟨S,hS,haS,hbS⟩ := P.exists_AAA_pair_of_p_seven c hp ha hb hn
  have hBoth : Fa ∩ Fb = {S} := by
    ext e
    constructor
    · intro he
      obtain ⟨heA,heB⟩ := mem_inter.mp he
      have ⟨hef,hae⟩ := mem_filter.mp heA
      have hbe := (mem_filter.mp heB).2
      have hEq := P.owner_unique (mem_filter.mp hef).1 (mem_filter.mp hS).1 (q := {a,b}) (by rw [card_pair hn])
        (insert_subset_iff.mpr ⟨hae,singleton_subset_iff.mpr hbe⟩)
        (insert_subset_iff.mpr ⟨haS,singleton_subset_iff.mpr hbS⟩)
      exact mem_singleton.mpr hEq
    · intro he
      obtain rfl := mem_singleton.mp he
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hS,haS⟩,mem_filter.mpr ⟨hS,hbS⟩⟩
  have hOnlyA : ∃ e ∈ F, a ∈ e ∧ b ∉ e := by
    have hpos : 0 < (Fa \ Fb).card := by
      have hSum := card_inter_add_card_sdiff Fa Fb
      rw [hBoth,card_singleton,hFa] at hSum
      omega
    obtain ⟨e,he⟩ := card_pos.mp hpos
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
    obtain ⟨hF,hae⟩ := mem_filter.mp h₁
    exact ⟨e,hF,hae,fun H => h₂ (mem_filter.mpr ⟨hF,H⟩)⟩
  have hOnlyB : ∃ e ∈ F, a ∉ e ∧ b ∈ e := by
    have hpos : 0 < (Fb \ Fa).card := by
      have hSum := card_inter_add_card_sdiff Fb Fa
      rw [inter_comm,hBoth,card_singleton,hFb] at hSum
      omega
    obtain ⟨e,he⟩ := card_pos.mp hpos
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp he
    obtain ⟨hF,hbe⟩ := mem_filter.mp h₁
    exact ⟨e,hF,fun H => h₂ (mem_filter.mpr ⟨hF,H⟩),hbe⟩
  have hNeither : ∃ e ∈ F, a ∉ e ∧ b ∉ e := by
    have H : ¬ F ⊆ Fa ∪ Fb := by
      intro J
      have h₁ := card_le_card J
      have h₂ := card_union_le Fa Fb
      omega
    obtain ⟨e,he⟩ := sdiff_nonempty.mpr H
    obtain ⟨hF,hNo⟩ := mem_sdiff.mp he
    exact ⟨e,hF,fun H => hNo (mem_union_left _ (mem_filter.mpr ⟨hF,H⟩)),
      fun H => hNo (mem_union_right _ (mem_filter.mpr ⟨hF,H⟩))⟩
  cases A <;> cases B
  · obtain ⟨e,he,h₁,h₂⟩ := hNeither
    exact ⟨e,he,by simp [h₁,h₂]⟩
  · obtain ⟨e,he,h₁,h₂⟩ := hOnlyB
    exact ⟨e,he,by simp [h₁,h₂]⟩
  · obtain ⟨e,he,h₁,h₂⟩ := hOnlyA
    exact ⟨e,he,by simp [h₁,h₂]⟩
  · exact ⟨S,hS,by simp [haS,hbS]⟩

/-- The one-anchor version follows by prescribing any other A vertex. -/
theorem Pack.prescribe_AAA_point_of_p_seven (P : Pack) (c : Cut) (hp : P.p c = 7)
    {a : Point} (ha : a ∈ c.A) (A : Bool) :
    ∃ e ∈ P.byACard c 3, (a ∈ e ↔ A = true) := by
  have hEr : (c.A.erase a).card = 6 := by rw [card_erase_of_mem ha,c.card_A]
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < (c.A.erase a).card by omega)
  obtain ⟨hba,hbA⟩ := mem_erase.mp hb
  obtain ⟨e,he,h₁,_⟩ := P.prescribe_AAA_pair_of_p_seven c hp ha hbA hba.symm A false
  exact ⟨e,he,h₁⟩

#print axioms Pack.AAA_pair_cover_of_p_seven
#print axioms Pack.prescribe_AAA_pair_of_p_seven
#print axioms Pack.prescribe_AAA_point_of_p_seven

end EFLF3.WeakCut
