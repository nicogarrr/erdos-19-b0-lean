module

public import EFLF3.WeakCut.B0FanoHOne

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- Every line meeting T once contributes exactly two to the sum of the
T+x costs over exterior x. -/
theorem Pack.sum_WWW_insert_cost (P : Pack) (c : Cut) {T : Triple}
    (hT : T ∈ P.byACard c 0) :
    ∑ x ∈ c.W \ T, (P.retainWWW c (insert x T)).card =
      2 * ((P.byACard c 0).filter (fun V => (V ∩ T).card = 1)).card := by
  classical
  let Q := P.byACard c 0
  let X := c.W \ T
  let G := Q.filter (fun V => (V ∩ T).card = 1)
  have hf (x : Point) (hx : x ∈ X) : (P.retainWWW c (insert x T)).card =
      ∑ V ∈ G, if x ∈ V then (1 : ℕ) else 0 := by
    rw [P.retainWWW_insert_WWW c hT (mem_sdiff.mp hx).2,← sum_filter,← card_eq_sum_ones]
    congr 1
    ext e
    simp only [G,Q,mem_filter]
    tauto
  rw [show c.W \ T = X from rfl, sum_congr rfl hf, sum_comm]
  have hSum (V : Triple) (hV : V ∈ G) : (∑ x ∈ X, if x ∈ V then (1 : ℕ) else 0) = 2 := by
    rw [← sum_filter,← card_eq_sum_ones]
    have hEq : X.filter (· ∈ V) = V \ T := by
      ext x
      simp only [X,mem_filter,mem_sdiff]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨P.WWW_subset_W c (mem_filter.mp hV).1 h.1,h.2⟩,h.1⟩⟩
    rw [hEq]
    have h := card_inter_add_card_sdiff V T
    have h₁ : (V ∩ T).card = 1 := (mem_filter.mp hV).2
    rw [h₁,P.card_each ⟨V,(mem_filter.mp (mem_filter.mp hV).1).1⟩] at h
    omega
  rw [sum_const_nat hSum,Nat.mul_comm]

/-- With four WWW and no exterior cost one, every T+x cost is zero or two.
Parity rules out a lone cost three, and two cost-three vertices would repeat
an exterior pair in all three WWW other than T. -/
theorem Pack.WWW_insert_cost_zero_or_two_of_no_one (P : Pack) (c : Cut)
    (hq : P.q c = 4) {T : Triple} (hT : T ∈ P.byACard c 0)
    (H : ∀ x ∈ c.W, x ∉ T → (P.retainWWW c (insert x T)).card ≠ 1) :
    ∀ x ∈ c.W, x ∉ T → (P.retainWWW c (insert x T)).card = 0 ∨
      (P.retainWWW c (insert x T)).card = 2 := by
  classical
  let Q := P.byACard c 0
  let X := c.W \ T
  let F (x : Point) := P.retainWWW c (insert x T)
  have hQ : Q.card = 4 := hq
  have hEr : (Q.erase T).card = 3 := by rw [card_erase_of_mem hT,hQ]
  have hf {x : Point} (hx : x ∈ X) : F x = Q.filter (fun e => x ∈ e ∧ (e ∩ T).card = 1) :=
    P.retainWWW_insert_WWW c hT (mem_sdiff.mp hx).2
  have hs {x : Point} (hx : x ∈ X) : F x ⊆ Q.erase T := by
    intro e he
    obtain ⟨heQ,hxe,_⟩ := mem_filter.mp (hf hx ▸ he)
    exact mem_erase.mpr ⟨fun H => (mem_sdiff.mp hx).2 (H ▸ hxe),heQ⟩
  have hb {x : Point} (hx : x ∈ X) : (F x).card ≤ 3 := hEr ▸ card_le_card (hs hx)
  have hNo {x : Point} (hx : x ∈ X) : (F x).card ≠ 1 := H x (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2
  have hUnique {x y : Point} (hx : x ∈ X) (hy : y ∈ X)
      (h₁ : (F x).card = 3) (h₂ : (F y).card = 3) : x = y := by
    by_contra hxy
    have heq₁ : F x = Q.erase T := eq_of_subset_of_card_le (hs hx) (by omega)
    have heq₂ : F y = Q.erase T := eq_of_subset_of_card_le (hs hy) (by omega)
    obtain ⟨e,f,g,hef,_,_,hEq⟩ := card_eq_three.mp hEr
    have hE : e ∈ Q.erase T := by simp [hEq]
    have hF : f ∈ Q.erase T := by simp [hEq]
    have hxE := (mem_filter.mp (hf hx ▸ heq₁.symm ▸ hE)).2.1
    have hxF := (mem_filter.mp (hf hx ▸ heq₁.symm ▸ hF)).2.1
    have hyE := (mem_filter.mp (hf hy ▸ heq₂.symm ▸ hE)).2.1
    have hyF := (mem_filter.mp (hf hy ▸ heq₂.symm ▸ hF)).2.1
    exact hef (P.owner_unique (mem_filter.mp (mem_erase.mp hE).2).1
      (mem_filter.mp (mem_erase.mp hF).2).1 (q := {x,y}) (by rw [card_pair hxy])
      (insert_subset_iff.mpr ⟨hxE,singleton_subset_iff.mpr hyE⟩)
      (insert_subset_iff.mpr ⟨hxF,singleton_subset_iff.mpr hyF⟩))
  intro x hx hxt
  have hxX : x ∈ X := mem_sdiff.mpr ⟨hx,hxt⟩
  change (F x).card = 0 ∨ (F x).card = 2
  by_contra! Hx
  have hX : (F x).card = 3 := by have := hb hxX; have := hNo hxX; omega
  let G := (X.erase x).filter (fun y => (F y).card = 2)
  have hOther (y : Point) (hy : y ∈ X.erase x) :
      (F y).card = if (F y).card = 2 then 2 else 0 := by
    obtain ⟨hne,hyX⟩ := mem_erase.mp hy
    have hNoThree : (F y).card ≠ 3 := fun H => hne (hUnique hyX hxX H hX)
    have hB := hb hyX
    have hN := hNo hyX
    split <;> omega
  have hSum := P.sum_WWW_insert_cost c hT
  change (∑ y ∈ X, (F y).card) = _ at hSum
  rw [← sum_erase_add _ _ hxX, hX, sum_congr rfl hOther, ← sum_filter] at hSum
  change (∑ _ ∈ G, 2) + 3 = _ at hSum
  rw [sum_const_nat (fun _ _ => rfl)] at hSum
  omega

#print axioms Pack.WWW_insert_cost_zero_or_two_of_no_one

end EFLF3.WeakCut
