module

public import EFLF3.WeakCut.Isolated

@[expose] public section

namespace EFLF3.WeakCut

open Finset
open scoped BigOperators

/-- The degree classes available as point colours for any exhaustive search. -/
def Pack.degreeClass (P : Pack) (k : ℕ) : Finset Point := univ.filter (P.degree · = k)

lemma Pack.support_eq_univ_of_z_zero (P : Pack) (hz : P.z = 0) : P.support = univ := by
  apply eq_univ_of_card
  have h := P.card_support_add_z
  simpa [hz] using h

lemma Pack.degree_pos_of_z_zero (P : Pack) (hz : P.z = 0) (x : Point) : 0 < P.degree x := by
  have hx : x ∈ P.support := by rw [P.support_eq_univ_of_z_zero hz]; exact mem_univ x
  obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
  exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hxe⟩⟩

lemma Pack.degree_le_d (P : Pack) (x : Point) : P.degree x ≤ P.d := le_sup (mem_univ x)

/-- All four profiles below are necessary candidates, not asserted realizable. -/
theorem Pack.z0d3_profiles (P : Pack) (hz : P.z = 0) (hd : P.d = 3) :
    let n₁ := (P.degreeClass 1).card
    let n₂ := (P.degreeClass 2).card
    let n₃ := (P.degreeClass 3).card
    (n₁, n₂, n₃) = (0, 6, 9) ∨ (n₁, n₂, n₃) = (1, 4, 10) ∨
      (n₁, n₂, n₃) = (2, 2, 11) ∨ (n₁, n₂, n₃) = (3, 0, 12) := by
  have hpos (x : Point) := P.degree_pos_of_z_zero hz x
  have hle (x : Point) := (P.degree_le_d x).trans (Nat.le_of_eq hd)
  have hs := P.sum_degrees
  rw [P.support_eq_univ_of_z_zero hz] at hs
  have hform (x : Point) : P.degree x =
      (if P.degree x = 1 then 1 else 0) + (if P.degree x = 2 then 2 else 0) +
        (if P.degree x = 3 then 3 else 0) := by
    specialize hpos x
    specialize hle x
    split <;> split <;> split <;> omega
  have hform' (x : Point) : (1 : ℕ) =
      (if P.degree x = 1 then 1 else 0) + (if P.degree x = 2 then 1 else 0) +
        (if P.degree x = 3 then 1 else 0) := by
    specialize hpos x
    specialize hle x
    split <;> split <;> split <;> omega
  have hadd : (P.degreeClass 1).card + (P.degreeClass 2).card + (P.degreeClass 3).card = 15 := by
    calc
      _ = ∑ x : Point, ((if P.degree x = 1 then 1 else 0) +
          (if P.degree x = 2 then 1 else 0) + (if P.degree x = 3 then 1 else 0)) := by
        simp [Pack.degreeClass, sum_add_distrib]
      _ = 15 := by simp [← hform']
  have hw : (P.degreeClass 1).card + (P.degreeClass 2).card * 2 +
      (P.degreeClass 3).card * 3 = 39 := by
    calc
      _ = ∑ x : Point, ((if P.degree x = 1 then 1 else 0) +
          (if P.degree x = 2 then 2 else 0) + (if P.degree x = 3 then 3 else 0)) := by
        simp [Pack.degreeClass, sum_add_distrib, ← sum_filter]
      _ = 39 := by simpa only [← hform] using hs
  dsimp only
  simp only [Prod.mk.injEq]
  omega

end EFLF3.WeakCut
