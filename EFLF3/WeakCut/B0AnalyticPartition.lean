module

public import EFLF3.WeakCut.B0SingleExchange

@[expose] public section

open Finset
namespace EFLF3.WeakCut

theorem Pack.p_le_seven_for_B0 (P : Pack) (c : Cut) : P.p c ≤ 7 := by
  let F := P.byACard c 3
  let pairs : Triple → Finset Triple := powersetCard 2
  have hMem (e : Triple) (he : e ∈ F) : e ∈ P.triples := (mem_filter.mp he).1
  have hSub (e : Triple) (he : e ∈ F) : e ⊆ c.A := by
    have h3 : e.card = 3 := P.card_each ⟨e,hMem e he⟩
    have ha : (e ∩ c.A).card = 3 := (mem_filter.mp he).2
    have hEq : e ∩ c.A = e := eq_of_subset_of_card_le inter_subset_left (by omega)
    intro x hx
    exact (mem_inter.mp (hEq.symm ▸ hx)).2
  have hd : (↑F : Set Triple).PairwiseDisjoint pairs := by
    rw [pairwiseDisjoint_iff]
    rintro e he f hf ⟨q,hq⟩
    change e ∈ F at he
    change f ∈ F at hf
    obtain ⟨hqe,hqf⟩ := mem_inter.mp hq
    have h1 := mem_powersetCard.mp hqe
    have h2 := mem_powersetCard.mp hqf
    exact P.owner_unique (hMem e he) (hMem f hf) (le_of_eq h1.2.symm) h1.1 h2.1
  have hs : F.biUnion pairs ⊆ c.A.powersetCard 2 := by
    intro q hq
    obtain ⟨e,he,hqe⟩ := mem_biUnion.mp hq
    obtain ⟨hsub,hc⟩ := mem_powersetCard.mp hqe
    exact mem_powersetCard.mpr ⟨hsub.trans (hSub e he),hc⟩
  have hc := card_le_card hs
  rw [card_biUnion hd, card_powersetCard, c.card_A] at hc
  have hpair (e : Triple) (he : e ∈ F) : (pairs e).card = 3 := by
    have h3 : e.card = 3 := P.card_each ⟨e,hMem e he⟩
    simp [pairs,card_powersetCard,h3]
  rw [sum_const_nat hpair] at hc
  change F.card * 3 ≤ 21 at hc
  change F.card ≤ 7
  omega

/-- Only a name for the exact existential conclusion of the B0 field. -/
abbrev Pack.B0Target (P : Pack) : Prop := ∃ d : Cut, P.r d = 1 ∨ P.r d = 2

/-- Exact missing formal premises for the analytic partition. Defining this
structure does not assert any of its fields. The complementary region
`p ≤ 6, h ≤ 3` is already proved in `B0SingleExchange`. -/
structure B0AnalyticRemainder : Prop where
  lowPHighH : ∀ (P : Pack) (c : Cut), P.r c = 0 → 5 ≤ P.h c →
    (P.p c ≤ 4 ∨ P.p c = 5 ∧ P.h c ≤ 7) → P.B0Target
  hFour : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.h c = 4 → P.B0Target
  pSevenLowH : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.p c = 7 → P.h c ≤ 3 → P.B0Target
  pFiveH8 : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.p c = 5 → P.h c = 8 → P.q c = 0 → P.B0Target
  pSixH5 : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.p c = 6 → P.h c = 5 → P.q c = 2 → P.B0Target
  pSixH6 : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.p c = 6 → P.h c = 6 → P.q c = 1 → P.B0Target
  pSixH7 : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.p c = 6 → P.h c = 7 → P.q c = 0 → P.B0Target
  pSevenH5 : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.p c = 7 → P.h c = 5 → P.q c = 1 → P.B0Target
  pSevenH6 : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.p c = 7 → P.h c = 6 → P.q c = 0 → P.B0Target

/-- Kernel-checked case splitter; its argument contains the unproved formal
slices. Neither B1 nor universal B0 is instantiated by this theorem. -/
theorem B0AnalyticRemainder.to_zeroToPositive (R : B0AnalyticRemainder) :
    ∀ (P : Pack) (c : Cut), P.r c = 0 → P.B0Target := by
  intro P c hr
  have hp := P.p_le_seven_for_B0 c
  have hs := P.tally c
  by_cases h₁ : P.h c ≤ 3
  · by_cases hp₁ : P.p c ≤ 6
    · exact P.zeroToPositive_of_p_le_six_h_le_three c hr hp₁ h₁
    · exact R.pSevenLowH P c hr (by omega) h₁
  by_cases h₄ : P.h c = 4
  · exact R.hFour P c hr h₄
  have hh : 5 ≤ P.h c := by omega
  by_cases hp₄ : P.p c ≤ 4
  · exact R.lowPHighH P c hr hh (Or.inl hp₄)
  have hc : P.p c = 5 ∨ P.p c = 6 ∨ P.p c = 7 := by omega
  rcases hc with h5 | h6 | h7
  · by_cases hh' : P.h c ≤ 7
    · exact R.lowPHighH P c hr hh (Or.inr ⟨h5,hh'⟩)
    · exact R.pFiveH8 P c hr h5 (by omega) (by omega)
  · have hh' : P.h c = 5 ∨ P.h c = 6 ∨ P.h c = 7 := by omega
    rcases hh' with hu | hu | hu
    · exact R.pSixH5 P c hr h6 hu (by omega)
    · exact R.pSixH6 P c hr h6 hu (by omega)
    · exact R.pSixH7 P c hr h6 hu (by omega)
  · have hh' : P.h c = 5 ∨ P.h c = 6 := by omega
    rcases hh' with hu | hu
    · exact R.pSevenH5 P c hr h7 hu (by omega)
    · exact R.pSevenH6 P c hr h7 hu (by omega)

#print axioms Pack.p_le_seven_for_B0
#print axioms B0AnalyticRemainder.to_zeroToPositive

end EFLF3.WeakCut
