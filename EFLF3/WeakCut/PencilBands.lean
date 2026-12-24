module

public import EFLF3.WeakCut.OrbitCounts
public import Mathlib.Tactic.IntervalCases

public section

namespace EFLF3.WeakCut

open Finset BigOperators

/-- The strict average inequality in a full-petal orbit, with the denominator cleared. -/
@[expose] def fullOrbitGood (d U f u n0 n1 n2 n3 : ℕ) : Prop :=
  n0 * fullOrbitHits d U f u 0 + n1 * fullOrbitHits d U f u 1 +
  n2 * fullOrbitHits d U f u 2 + n3 * fullOrbitHits d U f u 3 <
    3 * (d.choose f * U.choose u)

/-- Only a few of the full-petal orbits are needed. Each branch is linear
    arithmetic after reducing the four binomial coefficients. This does not
    enumerate packs, incidence classes, or SAT certificates. -/
lemma pencil_arithmetic (z d U n0 n1 n2 n3 : ℕ)
    (hz : z ≤ 1) (hdlo : 3 ≤ d) (hdhi : d ≤ 6) (hz0 : z = 0 → 4 ≤ d)
    (hfree : U + 2*d + 1 + z = 15)
    (htotal : n0 + n1 + n2 + n3 = 13 - d)
    (hTips : n1 + 2*n2 + 3*n3 ≤ 2*d*(d-1))
    (hUlo : U + (n1 + 2*n2 + 3*n3) ≤ 3*(13-d))
    (hUhi : 3*(13-d) ≤ d*U + (n1 + 2*n2 + 3*n3))
    (h0 : U < 3 → n0 = 0) (h1 : U < 2 → n1 = 0) :
    ∃ f u i, i ≤ z ∧ 1 + 2*f + u + i = 7 ∧ fullOrbitGood d U f u n0 n1 n2 n3 := by
  have hcases : (z = 0 ∧ d = 4) ∨
      (z = 0 ∧ d = 5) ∨
      (z = 0 ∧ d = 6) ∨
      (z = 1 ∧ d = 3) ∨
      (z = 1 ∧ d = 4) ∨
      (z = 1 ∧ d = 5) ∨
      (z = 1 ∧ d = 6) := by
    by_cases hh : z = 0
    · have h4 := hz0 hh
      omega
    · omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hU : U = 6 := by omega
    subst U
    have hgood : fullOrbitGood 4 6 0 6 n0 n1 n2 n3 ∨
        fullOrbitGood 4 6 3 0 n0 n1 n2 n3 ∨
        fullOrbitGood 4 6 1 4 n0 n1 n2 n3 ∨
        fullOrbitGood 4 6 2 2 n0 n1 n2 n3 := by
      change (n0 * 0 + n1 * 1 + n2 * 0 + n3 * 0 < 3) ∨
        (n0 * 0 + n1 * 0 + n2 * 2 + n3 * 3 < 12) ∨
        (n0 * 36 + n1 * 26 + n2 * 20 + n3 * 0 < 180) ∨
        (n0 * 18 + n1 * 27 + n2 * 30 + n3 * 45 < 270)
      have hb : n3 ≤ 9 := by omega
      interval_cases n3 <;> omega
    rcases hgood with h | h | h | h
    · exact ⟨0, 6, 0, by decide, by decide, h⟩
    · exact ⟨3, 0, 0, by decide, by decide, h⟩
    · exact ⟨1, 4, 0, by decide, by decide, h⟩
    · exact ⟨2, 2, 0, by decide, by decide, h⟩
  · have hU : U = 4 := by omega
    subst U
    have hgood : fullOrbitGood 5 4 3 0 n0 n1 n2 n3 ∨
        fullOrbitGood 5 4 1 4 n0 n1 n2 n3 := by
      change (n0 * 0 + n1 * 0 + n2 * 3 + n3 * 6 < 30) ∨
        (n0 * 0 + n1 * 4 + n2 * 2 + n3 * 0 < 15)
      omega
    rcases hgood with h | h
    · exact ⟨3, 0, 0, by decide, by decide, h⟩
    · exact ⟨1, 4, 0, by decide, by decide, h⟩
  · have hU : U = 2 := by omega
    subst U
    have hzero0 := h0 (by decide)
    have hgood : fullOrbitGood 6 2 3 0 n0 n1 n2 n3 := by
      change (n0 * 0 + n1 * 0 + n2 * 4 + n3 * 9 < 60)
      omega
    exact ⟨3, 0, 0, by decide, by decide, hgood⟩
  · have hU : U = 7 := by omega
    subst U
    have hgood : fullOrbitGood 3 7 1 3 n0 n1 n2 n3 ∨
        fullOrbitGood 3 7 2 1 n0 n1 n2 n3 := by
      change (n0 * 36 + n1 * 30 + n2 * 30 + n3 * 0 < 315) ∨
        (n0 * 0 + n1 * 4 + n2 * 8 + n3 * 21 < 63)
      omega
    rcases hgood with h | h
    · exact ⟨1, 3, 1, by decide, by decide, h⟩
    · exact ⟨2, 1, 1, by decide, by decide, h⟩
  · have hU : U = 5 := by omega
    subst U
    have hgood : fullOrbitGood 4 5 2 1 n0 n1 n2 n3 ∨
        fullOrbitGood 4 5 1 4 n0 n1 n2 n3 := by
      change (n0 * 0 + n1 * 6 + n2 * 8 + n3 * 15 < 90) ∨
        (n0 * 12 + n1 * 11 + n2 * 8 + n3 * 0 < 60)
      omega
    rcases hgood with h | h
    · exact ⟨2, 1, 1, by decide, by decide, h⟩
    · exact ⟨1, 4, 0, by decide, by decide, h⟩
  · have hU : U = 3 := by omega
    subst U
    have hgood : fullOrbitGood 5 3 2 1 n0 n1 n2 n3 := by
      change (n0 * 0 + n1 * 8 + n2 * 8 + n3 * 9 < 90)
      omega
    exact ⟨2, 1, 1, by decide, by decide, hgood⟩
  · have hU : U = 1 := by omega
    subst U
    have hzero0 := h0 (by decide)
    have hzero1 := h1 (by decide)
    have hgood : fullOrbitGood 6 1 3 0 n0 n1 n2 n3 := by
      change (n0 * 0 + n1 * 0 + n2 * 4 + n3 * 9 < 60)
      omega
    exact ⟨3, 0, 0, by decide, by decide, hgood⟩

/-- The seven bands handled by pencil averaging: z=0 and d=4,5,6, or
    z=1 and d=3,4,5,6. There is no incidence enumeration in the proof. -/
theorem Pack.weak_cut_of_pencil_bands (P : Pack) (hz : P.z ≤ 1)
    (hdlo : 3 ≤ P.d) (hdhi : P.d ≤ 6) (hz0 : P.z = 0 → 4 ≤ P.d) :
    ∃ c : Cut, P.aawCount c ≤ 2 := by
  obtain ⟨o, hmax⟩ := P.exists_max_center
  have hpos : 0 < (P.star o).card := by
    change 0 < P.degree o
    omega
  obtain ⟨e, he⟩ := card_pos.mp hpos
  obtain ⟨he', hoe⟩ := mem_filter.mp he
  have ho := P.triple_subset_support he' hoe
  have hfree := P.card_pencil_free ho
  have htotal := P.profile_total o
  have hTips := P.sum_offcenter_tips_le o
  rw [P.sum_offcenter_tips o] at hTips
  obtain ⟨hUlo, hUhi⟩ := P.free_incidence_bounds o
  rw [hmax] at hfree htotal hTips hUlo hUhi
  have h0 (h : (P.pencilFree o).card < 3) : P.profile o 0 = 0 :=
    P.profile_unavailable o 0 (by omega)
  have h1 (h : (P.pencilFree o).card < 2) : P.profile o 1 = 0 :=
    P.profile_unavailable o 1 (by omega)
  obtain ⟨f,u,i,hi,hs,havg⟩ := pencil_arithmetic P.z P.d (P.pencilFree o).card
    (P.profile o 0) (P.profile o 1) (P.profile o 2) (P.profile o 3)
    hz hdlo hdhi hz0 hfree htotal hTips hUlo hUhi h0 h1
  apply P.weak_cut_of_fullOrbit ho f u i hi hs
  simp only [fullOrbitGood] at havg
  simpa only [profileWeighted, sum_range_succ, sum_range_zero, zero_add, hmax] using havg

end EFLF3.WeakCut
