module

public import EFLF3.WeakCut.B0H8RedData

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- Red-triangle exception: with five blues, at least four vertices outside
it have no blue neighbor on the triangle, or a triangle plus one vertex
already gives cost one or two. The four outside vertices cannot be a
blue clique, so selecting a missing outside pair gives cost exactly two. -/
theorem B0H8_red_triangle (B : B0SmallFamily)
    (hB : B ⊆ (univ : B0SmallSet).powersetCard 2) (hBc : B.card = 5)
    (hRB : Disjoint (B0H8Red B0H8Triangle) B) :
    ∃ U ∈ (univ : B0SmallSet).powersetCard 4,
      B0ForcedCost ∅ (B0H8Red B0H8Triangle) U + (B.filter (· ⊆ U)).card = 1 ∨
      B0ForcedCost ∅ (B0H8Red B0H8Triangle) U + (B.filter (· ⊆ U)).card = 2 := by
  classical
  let T : B0SmallSet := {0,1,2}
  let E : B0SmallFamily := {{0,1},{0,2},{1,2}}
  let X : B0SmallSet := univ \ T
  let F (x : Fin 8) := B.filter (· ⊆ insert x T)
  have hEt : T.powersetCard 2 = E := by decide
  have hTc : T.card = 3 := by decide
  have hXc : X.card = 5 := by decide
  have hR : B0H8Red B0H8Triangle = E := rfl
  rw [hR] at hRB ⊢
  have hNoTin (g : B0SmallSet) (hg : g ∈ B) : ¬ g ⊆ T := by
    intro h
    have hM : g ∈ T.powersetCard 2 := mem_powersetCard.mpr ⟨h,(mem_powersetCard.mp (hB hg)).2⟩
    exact disjoint_left.mp hRB (hEt ▸ hM) hg
  have hFrom {g : B0SmallSet} {x : Fin 8} (h : g ∈ F x) : x ∈ g := by
    obtain ⟨hg,hx⟩ := mem_filter.mp h
    by_contra hn
    exact hNoTin g hg (fun y hy => (mem_insert.mp (hx hy)).resolve_left (fun H => hn (H ▸ hy)))
  have hBound (x : Fin 8) (hx : x ∈ X) : (F x).card ≤ 3 := by
    have hxt := (mem_sdiff.mp hx).2
    have hS : T.powersetCard 2 ⊆ (insert x T).powersetCard 2 := by
      intro e he
      obtain ⟨heT,h2⟩ := mem_powersetCard.mp he
      exact mem_powersetCard.mpr ⟨heT.trans (subset_insert _ _),h2⟩
    have hSub : F x ⊆ (insert x T).powersetCard 2 \ T.powersetCard 2 := by
      intro g hg
      obtain ⟨hgB,hgU⟩ := mem_filter.mp hg
      exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hgU,(mem_powersetCard.mp (hB hgB)).2⟩,
        fun H => hNoTin g hgB (mem_powersetCard.mp H).1⟩
    have H := card_le_card hSub
    rw [card_sdiff_of_subset hS,card_powersetCard,card_insert_of_notMem hxt,hTc,card_powersetCard,hTc] at H
    exact H
  by_contra H
  have h07 (x : Fin 8) (hx : x ∈ X) : (F x).card = 0 ∨ (F x).card = 3 := by
    have hxt := (mem_sdiff.mp hx).2
    have hu : insert x T ∈ (univ : B0SmallSet).powersetCard 4 := mem_powersetCard.mpr
      ⟨subset_univ _,by rw [card_insert_of_notMem hxt,hTc]⟩
    have hF : B0ForcedCost ∅ E (insert x T) = 0 := by
      have hEn : E.filter (fun g => (g ∩ insert x T).card = 1) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro g hg
        obtain ⟨hgE,hc⟩ := mem_filter.mp hg
        have hgT := mem_powersetCard.mp (hEt.symm ▸ hgE)
        rw [inter_eq_left.mpr (hgT.1.trans (subset_insert _ _)),hgT.2] at hc
        exact False.elim ((by decide : (2 : ℕ) ≠ 1) hc)
      simp [B0ForcedCost,hEn]
    have h1 : (F x).card ≠ 1 := fun h => H ⟨insert x T,hu,Or.inl (by rw [hF,zero_add]; exact h)⟩
    have h2 : (F x).card ≠ 2 := fun h => H ⟨insert x T,hu,Or.inr (by rw [hF,zero_add]; exact h)⟩
    have h := hBound x hx
    omega
  have hUniq (x y : Fin 8) (hx : x ∈ X) (hy : y ∈ X) (h₁ : (F x).card = 3) (h₂ : (F y).card = 3) : x = y := by
    by_contra hn
    have hD : Disjoint (F x) (F y) := by
      apply disjoint_left.mpr
      intro g hgx hgy
      have hY := hFrom hgy
      have hU := (mem_filter.mp hgx).2 hY
      exact (mem_insert.mp hU).elim (fun hh => hn hh.symm) (mem_sdiff.mp hy).2
    have hSub : F x ∪ F y ⊆ B := union_subset (filter_subset _ _) (filter_subset _ _)
    have h := card_le_card hSub
    rw [card_union_of_disjoint hD,h₁,h₂,hBc] at h
    omega
  let K := X.filter (fun x => (F x).card = 0)
  have hK : 4 ≤ K.card := by
    let J := X.filter (fun x => (F x).card = 3)
    have hJ : J.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨hX,h₁⟩ := mem_filter.mp hx
      obtain ⟨hY,h₂⟩ := mem_filter.mp hy
      exact hUniq x y hX hY h₁ h₂
    have hPart : K ∪ J = X := by
      ext x
      simp only [K,J,mem_union,mem_filter,← and_or_left]
      exact and_iff_left_of_imp (h07 x)
    have hLe := card_union_le K J
    rw [hPart,hXc] at hLe
    omega
  have hBluePair : K.powersetCard 2 ⊆ B := by
    intro g hg
    obtain ⟨hgK,hg2⟩ := mem_powersetCard.mp hg
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hg2
    have hx := mem_filter.mp (hgK (mem_insert_self _ _))
    have hy := mem_filter.mp (hgK (mem_insert_of_mem (mem_singleton_self _)))
    have hxT := (mem_sdiff.mp hx.1).2
    have hyT := (mem_sdiff.mp hy.1).2
    have hxF : F x = ∅ := card_eq_zero.mp hx.2
    have hyF : F y = ∅ := card_eq_zero.mp hy.2
    let U : B0SmallSet := {x,y,0,1}
    have hx₀ : x ≠ 0 := fun h => hxT (h.symm ▸ (by decide : (0 : Fin 8) ∈ T))
    have hx₁ : x ≠ 1 := fun h => hxT (h.symm ▸ (by decide : (1 : Fin 8) ∈ T))
    have hx₂ : x ≠ 2 := fun h => hxT (h.symm ▸ (by decide : (2 : Fin 8) ∈ T))
    have hy₀ : y ≠ 0 := fun h => hyT (h.symm ▸ (by decide : (0 : Fin 8) ∈ T))
    have hy₁ : y ≠ 1 := fun h => hyT (h.symm ▸ (by decide : (1 : Fin 8) ∈ T))
    have hy₂ : y ≠ 2 := fun h => hyT (h.symm ▸ (by decide : (2 : Fin 8) ∈ T))
    have hU : U ∈ (univ : B0SmallSet).powersetCard 4 := by
      apply mem_powersetCard.mpr
      refine ⟨subset_univ _,?_⟩
      have hu₁ : x ∉ ({y,0,1} : B0SmallSet) := by simp [hxy,hx₀,hx₁]
      have hu₂ : y ∉ ({0,1} : B0SmallSet) := by simp [hy₀,hy₁]
      change (insert x (insert y ({0,1} : B0SmallSet))).card = 4
      rw [card_insert_of_notMem hu₁,card_insert_of_notMem hu₂,card_pair (by decide : (0 : Fin 8) ≠ 1)]
    have hV₀ : (0 : Fin 8) ∈ U := by simp [U]
    have hV₁ : (1 : Fin 8) ∈ U := by simp [U]
    have hV₂ : (2 : Fin 8) ∉ U := by simp [U,hx₂.symm,hy₂.symm]
    have hfCost : B0ForcedCost ∅ E U = 2 := by
      have hEq₀ : ({0,1} : B0SmallSet) ∩ U = {0,1} := inter_eq_left.mpr (insert_subset_iff.mpr ⟨hV₀,singleton_subset_iff.mpr hV₁⟩)
      have hEq₁ : ({0,2} : B0SmallSet) ∩ U = {0} := by rw [insert_inter_of_mem hV₀]; simp [hV₂]
      have hEq₂ : ({1,2} : B0SmallSet) ∩ U = {1} := by rw [insert_inter_of_mem hV₁]; simp [hV₂]
      have heq : E.filter (fun a => (a ∩ U).card = 1) = ({{0,2},{1,2}} : B0SmallFamily) := by
        ext e
        simp only [E,mem_filter,mem_insert,mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl,hc⟩
          · rw [hEq₀,card_pair (by decide : (0 : Fin 8) ≠ 1)] at hc
            exact False.elim ((by decide : (2 : ℕ) ≠ 1) hc)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · simp [hEq₁]
          · simp [hEq₂]
      unfold B0ForcedCost
      rw [heq,filter_empty,card_empty,zero_add]
      decide
    have hfilt : B.filter (· ⊆ U) ⊆ {({x,y} : B0SmallSet)} := by
      intro e he
      obtain ⟨heB,heU⟩ := mem_filter.mp he
      have hxE : x ∈ e := by
        by_contra hn
        have hxS : e ⊆ insert y T := by
          intro z hz
          have huz := heU hz
          simp only [U,mem_insert,mem_singleton] at huz
          rcases huz with rfl | rfl | rfl | rfl
          · exact False.elim (hn hz)
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (by decide : (0 : Fin 8) ∈ T)
          · exact mem_insert_of_mem (by decide : (1 : Fin 8) ∈ T)
        exact notMem_empty e (hyF ▸ mem_filter.mpr ⟨heB,hxS⟩)
      have hyE : y ∈ e := by
        by_contra hn
        have hyS : e ⊆ insert x T := by
          intro z hz
          have huz := heU hz
          simp only [U,mem_insert,mem_singleton] at huz
          rcases huz with rfl | rfl | rfl | rfl
          · exact mem_insert_self _ _
          · exact False.elim (hn hz)
          · exact mem_insert_of_mem (by decide : (0 : Fin 8) ∈ T)
          · exact mem_insert_of_mem (by decide : (1 : Fin 8) ∈ T)
        exact notMem_empty e (hxF ▸ mem_filter.mpr ⟨heB,hyS⟩)
      exact mem_singleton.mpr (eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hxE,singleton_subset_iff.mpr hyE⟩)
        (by rw [(mem_powersetCard.mp (hB heB)).2,card_pair hxy])).symm
    by_contra hn
    have h0 : (B.filter (· ⊆ U)).card = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun e he => hn (mem_singleton.mp (hfilt he) ▸ (mem_filter.mp he).1)
    exact H ⟨U,hU,Or.inr (by rw [hfCost,h0])⟩
  have hM := card_le_card hBluePair
  rw [card_powersetCard,hBc] at hM
  have hCh := Nat.choose_le_choose 2 hK
  rw [show Nat.choose 4 2 = 6 by decide] at hCh
  omega

#print axioms B0H8_red_triangle

end EFLF3.WeakCut
