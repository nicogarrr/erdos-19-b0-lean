module

public import EFLF3.WeakCut.B0H8RedData

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- Edges at a vertex of a simple graph on eight labeled points. -/
def B0H8Inc (G : B0SmallFamily) (x : Fin 8) : B0SmallFamily := G.filter (x ∈ ·)

private theorem H8_degree_two_vertices (G : B0SmallFamily)
    (hG : G ⊆ (univ : B0SmallSet).powersetCard 2) {x y : Fin 8} (hxy : x ≠ y) :
    ((B0H8Inc G x) ∩ (B0H8Inc G y)).card ≤ 1 := by
  have hSub : (B0H8Inc G x) ∩ (B0H8Inc G y) ⊆ {({x,y} : B0SmallSet)} := by
    intro e he
    obtain ⟨heX,heY⟩ := mem_inter.mp he
    obtain ⟨heG,hxe⟩ := mem_filter.mp heX
    have hye := (mem_filter.mp heY).2
    have hLe : ({x,y} : B0SmallSet) ⊆ e := insert_subset_iff.mpr ⟨hxe,singleton_subset_iff.mpr hye⟩
    have hCe := (mem_powersetCard.mp (hG heG)).2
    have hE := eq_of_subset_of_card_le hLe (by rw [card_pair hxy,hCe])
    exact mem_singleton.mpr hE.symm
  simpa using card_le_card hSub

private theorem H8_degree_le_support (G : B0SmallFamily)
    (hG : G ⊆ (univ : B0SmallSet).powersetCard 2) {x : Fin 8} (hx : x ∈ G.biUnion id) :
    (B0H8Inc G x).card ≤ (G.biUnion id).card - 1 := by
  classical
  let I := B0H8Inc G x
  let f (e : B0SmallSet) := e.erase x
  have hSize (e : B0SmallSet) (he : e ∈ I) : (f e).card = 1 := by
    obtain ⟨heG,hxe⟩ := mem_filter.mp he
    rw [show f e = e.erase x from rfl,card_erase_of_mem hxe,(mem_powersetCard.mp (hG heG)).2]
  have hD : (↑I : Set B0SmallSet).PairwiseDisjoint f := by
    rw [pairwiseDisjoint_iff]
    rintro e he g hg ⟨y,hy⟩
    obtain ⟨hye,hyg⟩ := mem_inter.mp hy
    have hs (u : B0SmallSet) (hu : u ∈ I) (hy' : y ∈ f u) : f u = {y} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr hy') (by rw [hSize u hu,card_singleton])).symm
    obtain ⟨heG,hxe⟩ := mem_filter.mp he
    obtain ⟨hgG,hxg⟩ := mem_filter.mp hg
    have hE := (insert_erase hxe).symm
    have hF := (insert_erase hxg).symm
    change e = insert x (f e) at hE
    change g = insert x (f g) at hF
    rw [hs e he hye] at hE
    rw [hs g hg hyg] at hF
    exact hE.trans hF.symm
  have hSub : I.biUnion f ⊆ (G.biUnion id).erase x := by
    intro y hy
    obtain ⟨e,he,hye⟩ := mem_biUnion.mp hy
    exact mem_erase.mpr ⟨(mem_erase.mp hye).1,mem_biUnion.mpr ⟨e,(mem_filter.mp he).1,mem_of_mem_erase hye⟩⟩
  have H := card_le_card hSub
  rw [card_biUnion hD,sum_const_nat hSize,mul_one,card_erase_of_mem hx] at H
  exact H

/-- In an eight-edge simple graph on eight vertices, an edge has endpoint
degree sum at most seven. The proof only uses these edge and vertex bounds. -/
theorem B0H8_exists_sparse_blue_edge (G : B0SmallFamily)
    (hG : G ⊆ (univ : B0SmallSet).powersetCard 2) (hGc : G.card = 8) :
    ∃ x y : Fin 8, x ≠ y ∧ ({x,y} : B0SmallSet) ∈ G ∧
      (B0H8Inc G x).card + (B0H8Inc G y).card ≤ 7 := by
  classical
  let D := G.biUnion id
  let d (x : Fin 8) := (B0H8Inc G x).card
  have hd {x y : Fin 8} (hn : x ≠ y) : d x + d y ≤ 9 := by
    have hi := H8_degree_two_vertices G hG hn
    have hu : B0H8Inc G x ∪ B0H8Inc G y ⊆ G := union_subset (filter_subset _ _) (filter_subset _ _)
    have h := card_le_card hu
    have he := card_union_add_card_inter (B0H8Inc G x) (B0H8Inc G y)
    change (B0H8Inc G x ∪ B0H8Inc G y).card + (B0H8Inc G x ∩ B0H8Inc G y).card = d x + d y at he
    omega
  have hSum : ∑ x ∈ D, d x = 16 := by
    calc
      _ = ∑ x ∈ D, ∑ e ∈ G, if x ∈ e then (1 : ℕ) else 0 := by
        apply sum_congr rfl
        intro x _
        change (B0H8Inc G x).card = _
        rw [B0H8Inc,card_eq_sum_ones,sum_filter]
      _ = ∑ e ∈ G, ∑ x ∈ D, if x ∈ e then (1 : ℕ) else 0 := sum_comm
      _ = ∑ _ ∈ G, (2 : ℕ) := by
        apply sum_congr rfl
        intro e he
        rw [← sum_filter,← card_eq_sum_ones]
        have hE : D.filter (· ∈ e) = e := by
          ext x
          simp only [mem_filter]
          exact and_iff_right_of_imp (fun h => mem_biUnion.mpr ⟨e,he,h⟩)
        rw [hE,(mem_powersetCard.mp (hG he)).2]
      _ = _ := by rw [sum_const_nat (fun _ _ => rfl),hGc]
  have hPos {x : Fin 8} (hx : x ∈ D) : 0 < d x := by
    obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
    exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hxe⟩⟩
  have hLow : ∃ x ∈ D, d x ≤ 3 := by
    by_contra! H
    have hP : ∀ x ∈ D, 4 ≤ d x := fun x hx => by have := H x hx; omega
    have h := sum_le_sum hP
    rw [hSum,sum_const_nat (fun _ _ => rfl)] at h
    have hD : 0 < D.card := by
      by_contra! hn
      have h0 : D = ∅ := card_eq_zero.mp (by omega)
      rw [h0,sum_empty] at hSum
      omega
    obtain ⟨x,hx⟩ := card_pos.mp hD
    have hB := H8_degree_le_support G hG hx
    change d x ≤ D.card - 1 at hB
    have hL := hP x hx
    omega
  obtain ⟨x,hx,hxD⟩ := hLow
  by_contra! H
  have hOther {e : B0SmallSet} (he : e ∈ G) {x : Fin 8} (hx : x ∈ e) :
      ∃ y, x ≠ y ∧ e = {x,y} := by
    have h := (mem_powersetCard.mp (hG he)).2
    have h₁ : (e.erase x).card = 1 := by rw [card_erase_of_mem hx,h]
    obtain ⟨y,hy⟩ := card_eq_one.mp h₁
    have hY := (mem_erase.mp (hy.symm ▸ mem_singleton_self y)).1
    exact ⟨y,hY.symm,by rw [← hy,insert_erase hx]⟩
  obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
  obtain ⟨y,hxy,rfl⟩ := hOther he hxe
  have hxyD : 7 < d x + d y := H x y hxy he
  have hy₅ : 5 ≤ d y := by omega
  have hI : B0H8Inc G x = {({x,y} : B0SmallSet)} := by
    ext f
    constructor
    · intro hf
      obtain ⟨hfG,hxf⟩ := mem_filter.mp hf
      obtain ⟨z,hxz,rfl⟩ := hOther hfG hxf
      have hJ : 7 < d x + d z := H x z hxz hfG
      have hz₅ : 5 ≤ d z := by omega
      have hz : z = y := by
        by_contra hzy
        have J := hd hzy
        omega
      subst z
      exact mem_singleton_self _
    · intro hf
      obtain rfl := mem_singleton.mp hf
      exact mem_filter.mpr ⟨he,mem_insert_self _ _⟩
  have hx₁ : d x = 1 := by change (B0H8Inc G x).card = 1; rw [hI,card_singleton]
  have hy₇ : 7 ≤ d y := by omega
  have hDy : y ∈ D := mem_biUnion.mpr ⟨_,he,mem_insert_of_mem (mem_singleton_self _)⟩
  have hY := H8_degree_le_support G hG hDy
  change d y ≤ D.card - 1 at hY
  have hD₈ : D.card ≤ 8 := by
    have J := card_le_card (subset_univ D)
    simpa using J
  have hyc : (B0H8Inc G y).card = 7 := by change d y = 7; omega
  have hIy : B0H8Inc G y ⊆ G := filter_subset _ _
  have hRest : (G \ B0H8Inc G y).card = 1 := by rw [card_sdiff_of_subset hIy,hGc,hyc]
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (G \ B0H8Inc G y).card by omega)
  obtain ⟨hfG,hfy⟩ := mem_sdiff.mp hf
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp (mem_powersetCard.mp (hG hfG)).2
  have hya : a ≠ y := fun h => hfy (mem_filter.mpr ⟨hfG,h ▸ mem_insert_self a {b}⟩)
  have hyb : b ≠ y := fun h => hfy (mem_filter.mpr ⟨hfG,h ▸ mem_insert_of_mem (mem_singleton_self b)⟩)
  have hSmall {z : Fin 8} (hne : z ≠ y) : d z ≤ 2 := by
    have hA := H8_degree_two_vertices G hG hne
    have hs : B0H8Inc G z \ B0H8Inc G y ⊆ G \ B0H8Inc G y :=
      fun e he => mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp he).1).1,(mem_sdiff.mp he).2⟩
    have hB := card_le_card hs
    have h := card_inter_add_card_sdiff (B0H8Inc G z) (B0H8Inc G y)
    change _ = d z at h
    omega
  have H₀ : 7 < d a + d b := H a b hab hfG
  have H₁ := hSmall hya
  have H₂ := hSmall hyb
  omega

#print axioms B0H8_exists_sparse_blue_edge

end EFLF3.WeakCut
