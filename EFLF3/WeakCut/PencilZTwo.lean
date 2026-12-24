module

public import EFLF3.WeakCut.PencilBands

public section

namespace EFLF3.WeakCut

open Finset BigOperators

lemma Pack.max_center_supported (P : Pack) (hd : 0 < P.d) :
    ∃ o ∈ P.support, P.degree o = P.d := by
  obtain ⟨o, ho⟩ := P.exists_max_center
  have hpos : 0 < (P.star o).card := by change 0 < P.degree o; omega
  obtain ⟨e, he⟩ := card_pos.mp hpos
  obtain ⟨he', hoe⟩ := mem_filter.mp he
  exact ⟨o, P.triple_subset_support he' hoe, ho⟩

/-- If there are two free supported points, at most one off-centre triple
    uses them both, since they have a unique possible owner as a pair. -/
lemma Pack.profile_one_le_one_of_card_free_two (P : Pack) (o : Point)
    (hU : (P.pencilFree o).card = 2) : P.profile o 1 ≤ 1 := by
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨he', htE⟩ := mem_filter.mp he
  obtain ⟨hf', htF⟩ := mem_filter.mp hf
  have hE := P.offcenter_split he'
  have hF := P.offcenter_split hf'
  have heq : e ∩ P.pencilFree o = P.pencilFree o :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  have hfq : f ∩ P.pencilFree o = P.pencilFree o :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  exact P.owner_unique (P.mem_nonPencil.mp he').1 (P.mem_nonPencil.mp hf').1 (by omega)
    (heq ▸ inter_subset_left) (hfq ▸ inter_subset_left)

/-- At z=2,d=6 every off-centre triple uses three distinct petals. A uniformly
    chosen pair of whole petals makes it AAW in three of the fifteen cuts. -/
theorem Pack.cut_le_one_of_z_two_d_six (P : Pack) (hz : P.z = 2) (hd : P.d = 6) :
    ∃ c : Cut, P.aawCount c ≤ 1 := by
  obtain ⟨o, ho, hmax⟩ := P.max_center_supported (by omega)
  have hd6 : P.degree o = 6 := hmax.trans hd
  have hfree := P.card_pencil_free ho
  have hU : (P.pencilFree o).card = 0 := by omega
  have n0 := P.profile_unavailable o 0 (by omega)
  have n1 := P.profile_unavailable o 1 (by omega)
  have n2 := P.profile_unavailable o 2 (by omega)
  have hsum := P.profile_total o
  apply P.cut_of_fullOrbit_lt_succ ho 1 2 0 2 (by omega) (by decide)
  simp only [profileWeighted, sum_range_succ, sum_range_zero, zero_add, hd6, hU]
  change P.profile o 0 * 0 + P.profile o 1 * 0 + P.profile o 2 * 1 +
    P.profile o 3 * 3 < 30
  omega

/-- At z=2,d=5, use either two full petals and no free points, or one full
    petal and both free points. The centre and both isolates are always in A. -/
theorem Pack.cut_le_one_of_z_two_d_five (P : Pack) (hz : P.z = 2) (hd : P.d = 5) :
    ∃ c : Cut, P.aawCount c ≤ 1 := by
  obtain ⟨o, ho, hmax⟩ := P.max_center_supported (by omega)
  have hd5 : P.degree o = 5 := hmax.trans hd
  have hfree := P.card_pencil_free ho
  have hU : (P.pencilFree o).card = 2 := by omega
  have n0 := P.profile_unavailable o 0 (by omega)
  have hc := P.profile_one_le_one_of_card_free_two o hU
  have htotal := P.profile_total o
  by_cases hY : P.profile o 1 * 4 + P.profile o 2 * 2 < 10
  · apply P.cut_of_fullOrbit_lt_succ ho 1 1 2 2 (by omega) (by decide)
    simp only [profileWeighted, sum_range_succ, sum_range_zero, zero_add, hd5, hU]
    change P.profile o 0 * 15 + P.profile o 1 * 4 + P.profile o 2 * 2 +
      P.profile o 3 * 0 < 10
    omega
  · apply P.cut_of_fullOrbit_lt_succ ho 1 2 0 2 (by omega) (by decide)
    simp only [profileWeighted, sum_range_succ, sum_range_zero, zero_add, hd5, hU]
    change P.profile o 0 * 0 + P.profile o 1 * 0 + P.profile o 2 * 1 +
      P.profile o 3 * 3 < 20
    omega

/-- The free pairs used by residual triples are all different. Each residual
    with one petal point uses one free pair, and a wholly free residual uses three. -/
lemma Pack.free_pair_budget (P : Pack) (o : Point) :
    P.profile o 1 + 3 * P.profile o 0 ≤ (P.pencilFree o).card.choose 2 := by
  let U := P.pencilFree o
  let R := P.nonPencil o
  let pairs (e : Triple) := (e ∩ U).powersetCard 2
  have hdis : (↑R : Set Triple).PairwiseDisjoint pairs := by
    rw [pairwiseDisjoint_iff]
    rintro e he f hf ⟨p,hp⟩
    obtain ⟨heP,hfP⟩ := mem_inter.mp hp
    obtain ⟨heS,hpc⟩ := mem_powersetCard.mp heP
    have hfS := (mem_powersetCard.mp hfP).1
    exact P.owner_unique (P.mem_nonPencil.mp he).1 (P.mem_nonPencil.mp hf).1 (by omega)
      (heS.trans inter_subset_left) (hfS.trans inter_subset_left)
  have hsub : R.biUnion pairs ⊆ U.powersetCard 2 := by
    intro p hp
    obtain ⟨e,_,hpe⟩ := mem_biUnion.mp hp
    obtain ⟨hps,hpc⟩ := mem_powersetCard.mp hpe
    exact mem_powersetCard.mpr ⟨hps.trans inter_subset_right,hpc⟩
  have hpair := card_le_card hsub
  rw [card_biUnion hdis, card_powersetCard] at hpair
  have hcount (e : Triple) (he : e ∈ R) : (pairs e).card = (3 - P.tipCount o e).choose 2 := by
    have hs := P.offcenter_split he
    change P.tipCount o e + (e ∩ U).card = 3 at hs
    have hh : (e ∩ U).card = 3 - P.tipCount o e := by omega
    change ((e ∩ U).powersetCard 2).card = _
    rw [card_powersetCard, hh]
  have hsum := sum_fiberwise_of_maps_to (t := range 4) (g := P.tipCount o) (s := R)
    (fun e he => mem_range.mpr (Nat.lt_succ_of_le (P.tipCount_le_three he)))
    (fun e => (3 - P.tipCount o e).choose 2)
  rw [sum_congr rfl hcount, ← hsum] at hpair
  have hf (j : ℕ) : (∑ e ∈ R.filter (fun e => P.tipCount o e = j), (3 - P.tipCount o e).choose 2) =
      P.profile o j * (3 - j).choose 2 := by
    calc
      _ = ∑ _e ∈ R.filter (fun e => P.tipCount o e = j), (3 - j).choose 2 := by
        apply sum_congr rfl
        intro e he
        rw [(mem_filter.mp he).2]
      _ = _ := by simp [Pack.profile, R]
  simp only [hf, sum_range_succ, sum_range_zero, zero_add] at hpair
  change P.profile o 0 * 3 + P.profile o 1 * 1 + P.profile o 2 * 0 +
    P.profile o 3 * 0 ≤ U.card.choose 2 at hpair
  change _ ≤ U.card.choose 2
  omega

/-- At z=2,d=4, use either two whole petals, one whole petal plus two free
    points, or all four free points. The third orbit is a single cut. -/
theorem Pack.cut_le_one_of_z_two_d_four (P : Pack) (hz : P.z = 2) (hd : P.d = 4) :
    ∃ c : Cut, P.aawCount c ≤ 1 := by
  obtain ⟨o, ho, hmax⟩ := P.max_center_supported (by omega)
  have hd4 : P.degree o = 4 := hmax.trans hd
  have hfree := P.card_pencil_free ho
  have hU : (P.pencilFree o).card = 4 := by omega
  have hpair := P.free_pair_budget o
  rw [hU] at hpair
  change P.profile o 1 + 3 * P.profile o 0 ≤ 6 at hpair
  have htotal := P.profile_total o
  by_cases hZ : P.profile o 1 ≤ 1
  · apply P.cut_of_fullOrbit_lt_succ ho 1 0 4 2 (by omega) (by decide)
    simp only [profileWeighted, sum_range_succ, sum_range_zero, zero_add, hd4, hU]
    change P.profile o 0 * 0 + P.profile o 1 * 1 + P.profile o 2 * 0 +
      P.profile o 3 * 0 < 2
    omega
  · by_cases hX : P.profile o 2 + 3 * P.profile o 3 < 12
    · apply P.cut_of_fullOrbit_lt_succ ho 1 2 0 2 (by omega) (by decide)
      simp only [profileWeighted, sum_range_succ, sum_range_zero, zero_add, hd4, hU]
      change P.profile o 0 * 0 + P.profile o 1 * 0 + P.profile o 2 * 1 +
        P.profile o 3 * 3 < 12
      omega
    · apply P.cut_of_fullOrbit_lt_succ ho 1 1 2 2 (by omega) (by decide)
      simp only [profileWeighted, sum_range_succ, sum_range_zero, zero_add, hd4, hU]
      change P.profile o 0 * 12 + P.profile o 1 * 7 + P.profile o 2 * 6 +
        P.profile o 3 * 0 < 48
      omega

/-- At z=2,d=3, the free points have 18 residual incidences. This follows
    from their capacity of 18, the tip capacity of 12 and the total of 30. -/
theorem Pack.cut_le_one_of_z_two_d_three (P : Pack) (hz : P.z = 2) (hd : P.d = 3) :
    ∃ c : Cut, P.aawCount c ≤ 1 := by
  obtain ⟨o, ho, hmax⟩ := P.max_center_supported (by omega)
  have hd3 : P.degree o = 3 := hmax.trans hd
  have hfree := P.card_pencil_free ho
  have hU : (P.pencilFree o).card = 6 := by omega
  have htotal := P.profile_total o
  have hTips := P.sum_offcenter_tips_le o
  rw [P.sum_offcenter_tips] at hTips
  obtain ⟨_, hUhi⟩ := P.free_incidence_bounds o
  rw [hd3, hd] at hTips
  rw [hd3, hd, hU] at hUhi
  have hinc : P.profile o 2 + 2 * P.profile o 1 + 3 * P.profile o 0 = 18 := by omega
  by_cases hZ : P.profile o 1 ≤ 1
  · apply P.cut_of_fullOrbit_lt_succ ho 1 0 6 0 (by omega) (by decide)
    simp only [profileWeighted, sum_range_succ, sum_range_zero, zero_add, hd3, hU]
    change P.profile o 0 * 0 + P.profile o 1 * 1 + P.profile o 2 * 0 +
      P.profile o 3 * 0 < 2
    omega
  · by_cases hY : P.profile o 0 * 9 + P.profile o 1 * 10 + P.profile o 2 * 10 < 90
    · apply P.cut_of_fullOrbit_lt_succ ho 1 1 2 2 (by omega) (by decide)
      simp only [profileWeighted, sum_range_succ, sum_range_zero, zero_add, hd3, hU]
      change P.profile o 0 * 9 + P.profile o 1 * 10 + P.profile o 2 * 10 +
        P.profile o 3 * 0 < 90
      omega
    · apply P.cut_of_fullOrbit_lt_succ ho 1 2 0 2 (by omega) (by decide)
      simp only [profileWeighted, sum_range_succ, sum_range_zero, zero_add, hd3, hU]
      change P.profile o 0 * 0 + P.profile o 1 * 0 + P.profile o 2 * 1 +
        P.profile o 3 * 3 < 6
      omega

/-- A pencil of degree seven exhausts the ground set apart from its centre.
    Choosing three full petals gives average 72/35, hence at most two AAW. -/
theorem Pack.weak_cut_of_d_seven (P : Pack) (hd : P.d = 7) :
    ∃ c : Cut, P.aawCount c ≤ 2 := by
  obtain ⟨o, ho, hmax⟩ := P.max_center_supported (by omega)
  have hd7 : P.degree o = 7 := hmax.trans hd
  have hfree := P.card_pencil_free ho
  have hU : (P.pencilFree o).card = 0 := by omega
  have n0 := P.profile_unavailable o 0 (by omega)
  have n1 := P.profile_unavailable o 1 (by omega)
  have n2 := P.profile_unavailable o 2 (by omega)
  have hsum := P.profile_total o
  apply P.cut_of_fullOrbit_lt_succ ho 2 3 0 0 (by omega) (by decide)
  simp only [profileWeighted, sum_range_succ, sum_range_zero, zero_add, hd7, hU]
  change P.profile o 0 * 0 + P.profile o 1 * 0 + P.profile o 2 * 5 +
    P.profile o 3 * 12 < 105
  omega

lemma Pack.degree_min_max (P : Pack) : 3 ≤ P.d ∧ 2 * P.d + 1 + P.z ≤ 15 := by
  have h39 := P.sum_degrees
  have hs := P.card_support_add_z
  have hl : 3 ≤ P.d := by
    by_contra! hn
    have hu : (∑ x ∈ P.support, P.degree x) ≤ 2 * P.support.card := by
      calc
        _ ≤ ∑ _x ∈ P.support, (2 : ℕ) := by
          apply sum_le_sum
          intro x _
          have h : P.degree x ≤ P.d := le_sup (mem_univ x)
          omega
        _ = _ := by simp [Nat.mul_comm]
    omega
  obtain ⟨o, ho, hmax⟩ := P.max_center_supported (by omega)
  have hk := P.card_pencil_free ho
  omega

/-- With exactly two isolates, all possible maximum degrees are covered by
    the four analytic pencil arguments. -/
theorem Pack.cut_le_one_of_z_two (P : Pack) (hz : P.z = 2) :
    ∃ c : Cut, P.aawCount c ≤ 1 := by
  obtain ⟨hdlo, hdhi⟩ := P.degree_min_max
  have hd : P.d = 3 ∨ P.d = 4 ∨ P.d = 5 ∨ P.d = 6 := by omega
  rcases hd with hd | hd | hd | hd
  · exact P.cut_le_one_of_z_two_d_three hz hd
  · exact P.cut_le_one_of_z_two_d_four hz hd
  · exact P.cut_le_one_of_z_two_d_five hz hd
  · exact P.cut_le_one_of_z_two_d_six hz hd

/-- Every weak-cut band except z=0,d=3, covered directly in the Lean kernel.
    The optional stronger bound of one AAW at z=1,d=6 is external; its weak
    bound of two is already proved by the pencil bands. -/
theorem Pack.weak_cut_of_not_z_zero_d_three (P : Pack) (h : ¬ (P.z = 0 ∧ P.d = 3)) :
    ∃ c : Cut, P.aawCount c ≤ 2 := by
  obtain ⟨hl, hu⟩ := P.degree_min_max
  by_cases hz3 : 3 ≤ P.z
  · exact P.weak_cut_of_three_le_z hz3
  by_cases hz2 : P.z = 2
  · obtain ⟨c, hc⟩ := P.cut_le_one_of_z_two hz2
    exact ⟨c, by omega⟩
  by_cases hd7 : P.d = 7
  · exact P.weak_cut_of_d_seven hd7
  exact P.weak_cut_of_pencil_bands (by omega) hl (by omega) (by
    intro hz
    have hn : P.d ≠ 3 := fun hd => h ⟨hz, hd⟩
    omega)

/-- The universal statement reduces to a single remaining weak-cut band.
    The external certificate for that band is not a Lean assumption or a
    kernel-checked proof in this package; a caller must supply a theorem. -/
theorem weakUniversal_of_z_zero_d_three
    (residual : ∀ P : Pack, P.z = 0 → P.d = 3 → ∃ c : Cut, P.aawCount c ≤ 2) :
    WeakUniversalStatement := by
  intro P
  by_cases h : P.z = 0 ∧ P.d = 3
  · exact residual P h.1 h.2
  · exact P.weak_cut_of_not_z_zero_d_three h

/-- The three additional analytic bands with at most one AAW. -/
theorem Pack.cut_le_one_of_z_two_of_four_le_d_le_six (P : Pack) (hz : P.z = 2)
    (hdlo : 4 ≤ P.d) (hdhi : P.d ≤ 6) : ∃ c : Cut, P.aawCount c ≤ 1 := by
  have h : P.d = 4 ∨ P.d = 5 ∨ P.d = 6 := by omega
  rcases h with h | h | h
  · exact P.cut_le_one_of_z_two_d_four hz h
  · exact P.cut_le_one_of_z_two_d_five hz h
  · exact P.cut_le_one_of_z_two_d_six hz h

end EFLF3.WeakCut
