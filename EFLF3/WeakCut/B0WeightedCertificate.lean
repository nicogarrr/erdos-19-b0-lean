module

public import EFLF3.WeakCut.B0WWWFiveMarks
public import Mathlib.Data.Fintype.Sum

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- The AAW contribution forced by the fixed old WWW lines and red marks,
without the blue marks. -/
def B0ForcedCost {α : Type*} [DecidableEq α] (T R : Finset (Finset α)) (U : Finset α) : ℕ :=
  (T.filter fun t => (t ∩ U).card = 2).card + (R.filter fun e => (e ∩ U).card = 1).card

/-- A weighted four-set certificate: each tested set starts with cost one or
two, and the sum of its blue demands exceeds the available blue incidences. -/
structure B0WeightedCert {α : Type*} [DecidableEq α] (W : Finset α)
    (T R C : Finset (Finset α)) (blueCount cap : ℕ) : Prop where
  choices : ∀ U ∈ C, U ⊆ W ∧ U.card = 4
  forcedPos : ∀ U ∈ C, 0 < B0ForcedCost T R U
  forcedLe : ∀ U ∈ C, B0ForcedCost T R U ≤ 2
  capEach : ∀ e ∈ W.powersetCard 2, e ∉ R → (∀ t ∈ T, ¬ e ⊆ t) → (C.filter (e ⊆ ·)).card ≤ cap
  gap : blueCount * cap < ∑ U ∈ C, (3 - B0ForcedCost T R U)

/-- A weighted certificate forces a four-set with exact new cost one or two. -/
theorem B0WeightedCert.witness {α : Type*} [DecidableEq α] {W : Finset α}
    {T R B C : Finset (Finset α)} {n m : ℕ} (h : B0WeightedCert W T R C n m)
    (hb : B ⊆ W.powersetCard 2) (hB : B.card = n) (hRB : Disjoint R B)
    (hTB : ∀ e ∈ B, ∀ t ∈ T, ¬ e ⊆ t) :
    ∃ U ∈ W.powersetCard 4,
      B0ForcedCost T R U + (B.filter (· ⊆ U)).card = 1 ∨
      B0ForcedCost T R U + (B.filter (· ⊆ U)).card = 2 := by
  classical
  by_contra H
  have hLo : ∀ U ∈ C, 3 - B0ForcedCost T R U ≤ (B.filter (· ⊆ U)).card := by
    intro U hU
    have hFor := h.forcedPos U hU
    have hU4 := mem_powersetCard.mpr (h.choices U hU)
    have h₁ : B0ForcedCost T R U + (B.filter (· ⊆ U)).card ≠ 1 := fun J => H ⟨U,hU4,Or.inl J⟩
    have h₂ : B0ForcedCost T R U + (B.filter (· ⊆ U)).card ≠ 2 := fun J => H ⟨U,hU4,Or.inr J⟩
    omega
  have hl := sum_le_sum hLo
  have hd : (∑ U ∈ C, (B.filter (· ⊆ U)).card) = ∑ e ∈ B, (C.filter (e ⊆ ·)).card := by
    simp only [card_eq_sum_ones,sum_filter]
    exact sum_comm
  have hu : (∑ e ∈ B, (C.filter (e ⊆ ·)).card) ≤ n * m := by
    calc
      _ ≤ ∑ _e ∈ B, m := by
        apply sum_le_sum
        intro e he
        exact h.capEach e (hb he) (fun J => disjoint_left.mp hRB J he) (hTB e he)
      _ = _ := by rw [sum_const_nat (fun _ _ => rfl),hB]
  rw [hd] at hl
  have hg := h.gap
  omega

/-- Forced cost is invariant under an injective relabeling. -/
theorem B0ForcedCost_map {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    (T R : Finset (Finset α)) (U : Finset α) :
    B0ForcedCost (T.map (Finset.mapEmbedding f).toEmbedding)
      (R.map (Finset.mapEmbedding f).toEmbedding) (U.map f) = B0ForcedCost T R U := by
  classical
  let F := (Finset.mapEmbedding f).toEmbedding
  have hEq (Q : Finset (Finset α)) (v : ℕ) :
      ((Q.map F).filter fun e => (e ∩ U.map f).card = v).card =
        (Q.filter fun e => (e ∩ U).card = v).card := by
    rw [filter_map, card_map]
    congr 1
    ext e
    simp only [mem_filter,Function.comp_def]
    change (e ∈ Q ∧ ((e.map f) ∩ (U.map f)).card = v) ↔ _
    simp only [← map_inter,card_map]
  rw [B0ForcedCost,B0ForcedCost,hEq T 2,hEq R 1]

/-- A proof certificate transfers to any injectively relabeled vertex set. -/
theorem B0WeightedCert.map {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β)
    {W : Finset α} {T R C : Finset (Finset α)} {n m : ℕ} (h : B0WeightedCert W T R C n m) :
    B0WeightedCert (W.map f) (T.map (Finset.mapEmbedding f).toEmbedding)
      (R.map (Finset.mapEmbedding f).toEmbedding) (C.map (Finset.mapEmbedding f).toEmbedding) n m := by
  classical
  let F := (Finset.mapEmbedding f).toEmbedding
  have fdef (u : Finset α) : F u = u.map f := rfl
  constructor
  · intro U hU
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hU
    obtain ⟨hs,h4⟩ := h.choices u hu
    rw [fdef,card_map]
    exact ⟨map_subset_map.mpr hs,h4⟩
  · intro U hU
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hU
    rw [fdef,B0ForcedCost_map]
    exact h.forcedPos u hu
  · intro U hU
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hU
    rw [fdef,B0ForcedCost_map]
    exact h.forcedLe u hu
  · intro e he her hEt
    rw [powersetCard_map] at he
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    have hnr : a ∉ R := fun J => her (mem_map.mpr ⟨a,J,rfl⟩)
    have hnt : ∀ t ∈ T, ¬ a ⊆ t := by
      intro t ht H
      exact hEt (F t) (mem_map.mpr ⟨t,ht,rfl⟩) (map_subset_map.mpr H)
    change ((C.map F).filter (F a ⊆ ·)).card ≤ m
    rw [filter_map,card_map]
    convert h.capEach a ha hnr hnt using 2
    ext u
    simp only [mem_filter,Function.comp_def]
    change (u ∈ C ∧ a.map f ⊆ u.map f) ↔ _
    simp only [map_subset_map]
  · change n * m < ∑ u ∈ C.map F, (3 - B0ForcedCost (T.map F) (R.map F) u)
    rw [sum_map]
    change n * m < ∑ u ∈ C, (3 - B0ForcedCost (T.map (Finset.mapEmbedding f).toEmbedding)
      (R.map (Finset.mapEmbedding f).toEmbedding) (u.map f))
    simpa only [B0ForcedCost_map] using h.gap

#print axioms B0WeightedCert.witness
#print axioms B0WeightedCert.map

end EFLF3.WeakCut
