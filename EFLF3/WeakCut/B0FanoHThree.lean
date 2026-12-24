module

public import EFLF3.WeakCut.B0LowHWWW

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- Two desired anchor bits can be imposed when they do not conflict. -/
theorem Pack.prescribe_AAA_compatible (P : Pack) (c : Cut) (hp : P.p c = 7)
    {a b : Point} (ha : a ∈ c.A) (hb : b ∈ c.A) (u v : Bool)
    (h : a = b → u = v) : ∃ e ∈ P.byACard c 3, (a ∈ e ↔ u = true) ∧ (b ∈ e ↔ v = true) := by
  by_cases hab : a = b
  · obtain ⟨e,he,hu⟩ := P.prescribe_AAA_point_of_p_seven c hp ha u
    exact ⟨e,he,hu,by simpa [← hab,← h hab] using hu⟩
  · exact P.prescribe_AAA_pair_of_p_seven c hp ha hb hab u v

/-- Any two distinct marks with compatible preferred bits can both be
neutralized on the same retained AAA line. -/
theorem Pack.neutral_two_of_compatible (P : Pack) (c : Cut) (hp : P.p c = 7)
    {U e f : Finset Point} (he : e ∈ P.byACard c 1) (hf : f ∈ P.byACard c 1)
    {a b : Point} (ha : e ∩ c.A = {a}) (hb : f ∩ c.A = {b})
    (h : a = b → ((e ∩ U).card = 2 ↔ (f ∩ U).card = 2)) :
    ∃ S ∈ P.byACard c 3,
      e ∉ P.retainRed c S U ∪ P.retainBlue c S U ∧
      f ∉ P.retainRed c S U ∪ P.retainBlue c S U := by
  have haA : a ∈ c.A := (mem_inter.mp (ha.symm ▸ mem_singleton_self a)).2
  have hbA : b ∈ c.A := (mem_inter.mp (hb.symm ▸ mem_singleton_self b)).2
  obtain ⟨S,hS,haS,hbS⟩ := P.prescribe_AAA_compatible c hp haA hbA
    (decide ((e ∩ U).card = 2)) (decide ((f ∩ U).card = 2)) (fun H => by simp [h H])
  exact ⟨S,hS,P.neutral_anchor_mark c hS he ha (by simpa using haS),
    P.neutral_anchor_mark c hS hf hb (by simpa using hbS)⟩

/-- For three marks at least two can be neutralized: either choose distinct
anchors, or pick two equal bits among three on the common anchor. -/
theorem Pack.exists_retainAAA_neutral_two_of_h_three (P : Pack) (c : Cut)
    (hp : P.p c = 7) (hh : P.h c = 3) (U : Finset Point) :
    ∃ S ∈ P.byACard c 3, (P.retainRed c S U).card + (P.retainBlue c S U).card ≤ 1 := by
  classical
  let M := P.byACard c 1
  have hc : M.card = 3 := hh
  obtain ⟨e,f,g,hef,heg,hfg,hM⟩ := card_eq_three.mp hc
  have he : e ∈ M := by simp [hM]
  have hf : f ∈ M := by simp [hM]
  have hg : g ∈ M := by simp [hM]
  obtain ⟨a,ha⟩ := card_eq_one.mp (mem_filter.mp he).2
  obtain ⟨b,hb⟩ := card_eq_one.mp (mem_filter.mp hf).2
  obtain ⟨d,hd⟩ := card_eq_one.mp (mem_filter.mp hg).2
  have two (v w : Triple) (hv : v ∈ M) (hw : w ∈ M) (hne : v ≠ w) {x y : Point}
      (hx : v ∩ c.A = {x}) (hy : w ∩ c.A = {y})
      (h : x = y → ((v ∩ U).card = 2 ↔ (w ∩ U).card = 2)) :
      ∃ S ∈ P.byACard c 3, (P.retainRed c S U).card + (P.retainBlue c S U).card ≤ 1 := by
    obtain ⟨S,hS,hvN,hwN⟩ := P.neutral_two_of_compatible c hp hv hw hx hy h
    let R := P.retainRed c S U
    let B := P.retainBlue c S U
    have hD : Disjoint R B := disjoint_left.mpr fun _ hR hB =>
      Nat.one_ne_zero ((mem_filter.mp hR).2.1.symm.trans (mem_filter.mp hB).2.1)
    have hs : R ∪ B ⊆ M \ {v,w} := by
      intro z hz
      have hzM : z ∈ M := by
        rcases mem_union.mp hz with H | H <;> exact (mem_filter.mp H).1
      have hzv : z ≠ v := fun H => hvN (H ▸ hz)
      have hzw : z ≠ w := fun H => hwN (H ▸ hz)
      exact mem_sdiff.mpr ⟨hzM,by simp [hzv,hzw]⟩
    have hj := card_le_card hs
    have hSub : ({v,w} : Finset Triple) ⊆ M := insert_subset_iff.mpr ⟨hv,singleton_subset_iff.mpr hw⟩
    rw [card_union_of_disjoint hD,card_sdiff_of_subset hSub,card_pair hne,hc] at hj
    exact ⟨S,hS,hj⟩
  by_cases h₁ : a ≠ b
  · exact two e f he hf hef ha hb (fun H => False.elim (h₁ H))
  by_cases h₂ : a ≠ d
  · exact two e g he hg heg ha hd (fun H => False.elim (h₂ H))
  by_cases h₀ : (e ∩ U).card = 2
  · by_cases h₁ : (f ∩ U).card = 2
    · exact two e f he hf hef ha hb (fun _ => by simp [h₀,h₁])
    by_cases h₂ : (g ∩ U).card = 2
    · exact two e g he hg heg ha hd (fun _ => by simp [h₀,h₂])
    · exact two f g hf hg hfg hb hd (fun _ => by simp [h₁,h₂])
  · by_cases h₁ : (f ∩ U).card = 2
    · by_cases h₂ : (g ∩ U).card = 2
      · exact two f g hf hg hfg hb hd (fun _ => by simp [h₁,h₂])
      · exact two e g he hg heg ha hd (fun _ => by simp [h₀,h₂])
    · exact two e f he hf hef ha hb (fun _ => by simp [h₀,h₁])

/-- The h=3 slice of pSevenLowH for the cut-only B0 field. -/
theorem Pack.zeroToPositive_of_p_seven_h_three (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 7) (hh : P.h c = 3) : P.B0Target := by
  have ht := P.tally c
  have hq : P.q c = 3 := by omega
  obtain ⟨U,hU,h4,hW⟩ := P.exists_enterFour_retainWWW_one_of_q_three c hq
  obtain ⟨S,hS,hM⟩ := P.exists_retainAAA_neutral_two_of_h_three c hp hh U
  let d := c.retainAndEnter S U (P.pureAAASubset c hS) hU
    (P.card_each ⟨S,(mem_filter.mp hS).1⟩) h4
  have hR := P.r_retainAAA_enterFour c S U hr hS hU h4
  change P.r d = _ at hR
  exact ⟨d,by omega⟩

#print axioms Pack.zeroToPositive_of_p_seven_h_three

end EFLF3.WeakCut
