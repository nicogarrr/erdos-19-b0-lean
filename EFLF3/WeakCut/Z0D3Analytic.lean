module

public import EFLF3.WeakCut.Z0D3PairCuts
public import EFLF3.WeakCut.PencilZTwo

@[expose] public section

namespace EFLF3.WeakCut

open Finset BigOperators

private def Pack.fullDegreeMates (P : Pack) (T : Triple) : Finset Triple :=
  (T.filter (fun v => P.degree v = 3)).biUnion (P.mates T)

private lemma Pack.fullDegreeMates_subset (P : Pack) (T : Triple) :
    P.fullDegreeMates T ⊆ P.near T := by
  intro X h
  obtain ⟨v,hv,hX⟩ := mem_biUnion.mp h
  exact P.mates_in_near (mem_filter.mp hv).1 hX

private lemma Pack.card_fullDegreeMates (P : Pack) {T : Triple} (hT : T ∈ P.triples) :
    (P.fullDegreeMates T).card = 2 * (T.filter (fun v => P.degree v = 3)).card := by
  unfold Pack.fullDegreeMates
  have hd : (↑(T.filter (fun v => P.degree v = 3)) : Set Point).PairwiseDisjoint (P.mates T) :=
    fun a ha b hb hab => P.mates_disjoint hT (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab
  rw [card_biUnion hd]
  calc
    _ = ∑ _v ∈ T.filter (fun v => P.degree v = 3), (2 : ℕ) := by
      apply sum_congr rfl
      intro v hv
      obtain ⟨hvT,hdv⟩ := mem_filter.mp hv
      rw [P.card_mates hT hvT,hdv]
    _ = _ := by simp [Nat.mul_comm]

private lemma Pack.degree_sum_bound (P : Pack) (hd : P.d = 3) {T : Triple} (hT : T ∈ P.triples) :
    P.iDegree T ≤ 3 + (T.filter (fun v => P.degree v = 3)).card := by
  rw [P.iDegree_sum hT]
  calc
    _ ≤ ∑ v ∈ T, (1 + if P.degree v = 3 then 1 else 0) := by
      apply sum_le_sum
      intro v _
      have hh := P.degree_le_d v
      split <;> omega
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter]
      simp [P.triple_card hT]

private lemma Pack.iDegree_sum_high_case (P : Pack) (hz : P.z = 0) (hd : P.d = 3)
    (hmin : ∀ T ∈ P.triples, 5 ≤ P.iDegree T) :
    ∑ T ∈ P.triples, P.iDegree T = 66 := by
  have hminv (v : Point) : 2 ≤ P.degree v := by
    by_contra! hh
    have hpv := P.degree_pos_of_z_zero hz v
    have h1v : P.degree v = 1 := by omega
    have hv : v ∈ P.support := by rw [P.support_eq_univ_of_z_zero hz]; exact mem_univ v
    obtain ⟨T,hT,hvT⟩ := mem_biUnion.mp hv
    change v ∈ T at hvT
    have hs : ∑ x ∈ T.erase v, (P.degree x - 1) ≤ 4 := by
      calc
        _ ≤ ∑ _x ∈ T.erase v, (2 : ℕ) := sum_le_sum fun x _ => by
          have hx := P.degree_le_d x
          omega
        _ = 4 := by simp [card_erase_of_mem hvT, P.triple_card hT]
    have h1 := P.iDegree_sum hT
    have h2 := hmin T hT
    rw [← sum_erase_add _ _ hvT, h1v] at h1
    omega
  have hform (v : Point) : P.degree v * (P.degree v - 1) + 6 = 4 * P.degree v := by
    have hlo := hminv v
    have hhi := P.degree_le_d v
    have h : P.degree v = 2 ∨ P.degree v = 3 := by omega
    rcases h with h | h <;> rw [h]
  have heq : (∑ T ∈ P.triples, P.iDegree T) =
      ∑ v ∈ P.support, P.degree v * (P.degree v - 1) := by
    change (∑ T ∈ P.triples, P.iDegree T) = ∑ v ∈ P.support,
      (P.triples.filter (v ∈ ·)).card * (P.degree v - 1)
    rw [← sum_weighted_incidence P.support P.triples (fun v => P.degree v - 1)]
    apply sum_congr rfl
    intro T hT
    rw [P.iDegree_sum hT, inter_eq_left.mpr (P.triple_subset_support hT)]
  have hsum := sum_congr (rfl : P.support = P.support) (fun v _ => hform v)
  rw [sum_add_distrib, ← mul_sum, P.sum_degrees] at hsum
  have hsup := P.card_support_add_z
  rw [heq]
  simp only [sum_const, nsmul_eq_mul] at hsum
  norm_cast at hsum
  omega

private def Pack.highEdges (P : Pack) : Finset Triple := P.triples.filter (fun X => P.iDegree X = 6)

private lemma Pack.high_degree_formula (P : Pack) (hd : P.d = 3)
    (hmin : ∀ X ∈ P.triples, 5 ≤ P.iDegree X) {X : Triple} (hx : X ∈ P.triples) :
    P.iDegree X = 5 + if X ∈ P.highEdges then 1 else 0 := by
  have hlo := hmin X hx
  have hhi := P.iDegree_le_six hd hx
  by_cases hh : P.iDegree X = 6
  · simp [Pack.highEdges,hx,hh]
  · simp [Pack.highEdges,hx,hh]; omega

private lemma Pack.card_high_edges (P : Pack) (hz : P.z = 0) (hd : P.d = 3)
    (hmin : ∀ X ∈ P.triples, 5 ≤ P.iDegree X) : P.highEdges.card = 1 := by
  have hs := sum_congr (rfl : P.triples = P.triples) (fun X hx => P.high_degree_formula hd hmin hx)
  rw [P.iDegree_sum_high_case hz hd hmin, sum_add_distrib, ←sum_filter] at hs
  have he : P.triples.filter (· ∈ P.highEdges) = P.highEdges :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (filter_subset _ _))
  rw [he] at hs
  simp [P.card_triples] at hs
  omega

private lemma Pack.bridge_budget (P : Pack) {T : Triple} (hT : T ∈ P.triples) :
    (∑ U ∈ P.far T, P.bridges T U) + (∑ X ∈ P.near T, P.bridges T X) +
      (P.near T).card ≤ ∑ X ∈ P.near T, P.iDegree X := by
  rw [P.sum_bridges (F := P.far T) (filter_subset _ _)]
  have hh := sum_le_sum (s := P.near T) (fun X hx => P.bridge_and_internal_bound hT hx)
  simpa [sum_add_distrib] using hh

private lemma Pack.sum_bad_bridges (P : Pack) (T : Triple) (F : Finset Triple)
    (hF : F ⊆ P.far T) (hb : ∀ U ∈ F, 2 ≤ P.bridges T U) :
    2 * F.card ≤ ∑ U ∈ P.far T, P.bridges T U := by
  calc
    _ = ∑ _U ∈ F, (2 : ℕ) := by simp [Nat.mul_comm]
    _ ≤ ∑ U ∈ F, P.bridges T U := sum_le_sum hb
    _ ≤ _ := sum_le_sum_of_subset hF

private lemma Pack.finish_far (P : Pack) {T U : Triple} (hT : T ∈ P.triples)
    (hU : U ∈ P.far T) (hs : P.iDegree T + P.iDegree U ≤ 10)
    (hbr : P.bridges T U ≤ 1) : ∃ c : Cut, P.aawCount c ≤ 2 := by
  obtain ⟨V,hVT,hVU⟩ := P.exists_third_far hT hU hs
  exact P.cut_of_far_with_third hT hU (mem_inter.mpr ⟨hVT,hVU⟩) hbr

private lemma Pack.finish_small (P : Pack) (hd : P.d = 3) {T : Triple}
    (hT : T ∈ P.triples) (ht : P.iDegree T ≤ 3) : ∃ c : Cut, P.aawCount c ≤ 2 := by
  have hf := P.card_far_add_degree hT
  have hb := P.bridge_budget hT
  have hmax : ∑ X ∈ P.near T, P.iDegree X ≤ 6 * (P.near T).card := by
    calc
      _ ≤ ∑ _X ∈ P.near T, (6 : ℕ) := sum_le_sum fun X hx => P.iDegree_le_six hd (mem_filter.mp hx).1
      _ = _ := by simp [Nat.mul_comm]
  by_contra hbad
  have hall (U : Triple) (hu : U ∈ P.far T) : 2 ≤ P.bridges T U := by
    by_contra! hh
    have hdu := P.iDegree_le_six hd (mem_filter.mp hu).1
    exact hbad (P.finish_far hT hu (by omega) (by omega))
  have hsum := P.sum_bad_bridges T (P.far T) (Finset.Subset.refl _) hall
  change (P.far T).card + (P.near T).card = 12 at hf
  change (P.near T).card ≤ 3 at ht
  omega

private lemma Pack.local_three_of_no_cut (P : Pack) {T X : Triple} (hT : T ∈ P.triples)
    (hx : X ∈ P.fullDegreeMates T) (hs : P.iDegree T + P.iDegree X ≤ 10)
    (bad : ¬ ∃ c : Cut, P.aawCount c ≤ 2) : 3 ≤ P.bridges T X := by
  obtain ⟨v,hv,hX⟩ := mem_biUnion.mp hx
  obtain ⟨hvT,hdeg⟩ := mem_filter.mp hv
  by_contra! hbr
  exact bad (P.cut_of_near_degree_three hT hX hvT hdeg hs (by omega))

private lemma Pack.finish_four (P : Pack) (hd : P.d = 3) {T : Triple}
    (hT : T ∈ P.triples) (ht : P.iDegree T = 4) : ∃ c : Cut, P.aawCount c ≤ 2 := by
  by_contra bad
  let B := P.near T
  have hB : B.card = 4 := ht
  have hM := P.card_fullDegreeMates hT
  have hMd := P.degree_sum_bound hd hT
  obtain ⟨K,hKM,hK⟩ := exists_subset_card_eq (s := P.fullDegreeMates T) (n := 2) (by omega)
  have hKB : K ⊆ B := hKM.trans (P.fullDegreeMates_subset T)
  have hHi (X : Triple) (hx : X ∈ B) : P.iDegree X ≤ 6 := P.iDegree_le_six hd (mem_filter.mp hx).1
  have h3 (X : Triple) (hx : X ∈ K) : 3 ≤ P.bridges T X :=
    P.local_three_of_no_cut hT (hKM hx) (by have hh := hHi X (hKB hx); omega) bad
  have hu (X Y : Triple) (hX : X ∈ K) (hY : Y ∈ B) (hne : Y ≠ X) : Y ∈ P.near X := by
    have hs : B ∩ P.near X ⊆ B.erase X := fun Z hZ => mem_erase.mpr
      ⟨(mem_filter.mp (mem_inter.mp hZ).2).2.1,(mem_inter.mp hZ).1⟩
    have hcard := h3 X hX
    change 3 ≤ (B ∩ P.near X).card at hcard
    have hh : B ∩ P.near X = B.erase X := eq_of_subset_of_card_le hs (by
      rw [card_erase_of_mem (hKB hX),hB]; exact hcard)
    exact (mem_inter.mp (hh ▸ mem_erase.mpr ⟨hne,hY⟩)).2
  have hl (X : Triple) (hx : X ∈ B) : 2 + (if X ∈ K then 1 else 0) ≤ P.bridges T X := by
    by_cases hX : X ∈ K
    · simpa [hX] using h3 X hX
    · have hs : K ⊆ B ∩ P.near X := by
        intro Y hy
        have hn : X ≠ Y := fun h => hX (h ▸ hy)
        exact mem_inter.mpr ⟨hKB hy,P.near_symm (mem_filter.mp (hKB hy)).1 (hu Y X hy hx hn)⟩
      simpa [hX,hK,Pack.bridges,B] using card_le_card hs
  have hlow := sum_le_sum (s := B) hl
  rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hKB] at hlow
  simp [hB,hK] at hlow
  have hbudget := P.bridge_budget hT
  have hhigh : ∑ X ∈ B, P.iDegree X ≤ 24 := by
    calc
      _ ≤ ∑ _X ∈ B, (6 : ℕ) := sum_le_sum hHi
      _ = _ := by simp [hB]
  have hfar := P.card_far_add_degree hT
  have hall (U : Triple) (hU : U ∈ P.far T) : 2 ≤ P.bridges T U := by
    by_contra! hh
    have hhu := P.iDegree_le_six hd (mem_filter.mp hU).1
    exact bad (P.finish_far hT hU (by omega) (by omega))
  have hr := P.sum_bad_bridges T (P.far T) (Finset.Subset.refl _) hall
  change _ + (∑ X ∈ B, P.bridges T X) + B.card ≤ ∑ X ∈ B, P.iDegree X at hbudget
  omega

private lemma Pack.small_of_not_high (P : Pack) (hd : P.d = 3) {X : Triple}
    (hX : X ∈ P.triples) (hh : X ∉ P.highEdges) : P.iDegree X ≤ 5 := by
  have h6 := P.iDegree_le_six hd hX
  by_contra! hn
  exact hh (mem_filter.mpr ⟨hX,by omega⟩)

private lemma exclude_at_most_one {α : Type*} [DecidableEq α] (F H : Finset α) (hH : H.card ≤ 1) :
    F.card ≤ (F \ H).card + 1 := by
  have h := card_inter_add_card_sdiff F H
  have h' := card_le_card (inter_subset_right : F ∩ H ⊆ H)
  omega

private lemma Pack.finish_high (P : Pack) (hz : P.z = 0) (hd : P.d = 3)
    (hmin : ∀ X ∈ P.triples, 5 ≤ P.iDegree X) : ∃ c : Cut, P.aawCount c ≤ 2 := by
  have hH := P.card_high_edges hz hd hmin
  have hTl := exclude_at_most_one P.triples P.highEdges hH.le
  have hN : (P.triples \ P.highEdges).Nonempty := card_pos.mp (by rw [P.card_triples] at hTl; omega)
  obtain ⟨T,hTlow⟩ := hN
  obtain ⟨hT, hTH⟩ := mem_sdiff.mp hTlow
  have hminT := hmin T hT
  have hmaxT := P.small_of_not_high hd hT hTH
  have hT5 : P.iDegree T = 5 := by omega
  let B := P.near T
  let D := P.far T
  have hB : B.card = 5 := hT5
  have hD : D.card = 7 := by have h := P.card_far_add_degree hT; change D.card + _ = 12 at h; omega
  let M := P.fullDegreeMates T \ P.highEdges
  have hM : 3 ≤ M.card := by
    have h4 := P.card_fullDegreeMates hT
    have h5 := P.degree_sum_bound hd hT
    have h6 := exclude_at_most_one (P.fullDegreeMates T) P.highEdges hH.le
    change _ ≤ M.card + 1 at h6
    omega
  obtain ⟨K,hKM,hK⟩ := exists_subset_card_eq hM
  have hKB : K ⊆ B := fun X hx => P.fullDegreeMates_subset T (mem_sdiff.mp (hKM hx)).1
  by_contra bad
  have h3 (X : Triple) (hx : X ∈ K) : 3 ≤ P.bridges T X := by
    obtain ⟨hxM,hxH⟩ := mem_sdiff.mp (hKM hx)
    have hX := (mem_filter.mp (hKB hx)).1
    have hX5 := P.small_of_not_high hd hX hxH
    exact P.local_three_of_no_cut hT hxM (by omega) bad
  have hposK : K.Nonempty := card_pos.mp (by omega)
  obtain ⟨X,hX⟩ := hposK
  have hY : ∃ Y ∈ B ∩ P.near X, Y ∉ K := by
    by_contra! hn
    have hsub : B ∩ P.near X ⊆ K.erase X := by
      intro Y hy
      exact mem_erase.mpr ⟨(mem_filter.mp (mem_inter.mp hy).2).2.1, hn Y hy⟩
    have h := card_le_card hsub
    rw [card_erase_of_mem hX,hK] at h
    have hh := h3 X hX
    change 3 ≤ (B ∩ P.near X).card at hh
    omega
  obtain ⟨Y,hYX,hYK⟩ := hY
  have hYB := (mem_inter.mp hYX).1
  have hy1 : 1 ≤ P.bridges T Y := by
    apply card_pos.mpr
    exact ⟨X,mem_inter.mpr ⟨hKB hX,P.near_symm (mem_filter.mp (hKB hX)).1 (mem_inter.mp hYX).2⟩⟩
  have hKsum : 9 ≤ ∑ X ∈ K, P.bridges T X := by
    calc
      _ = ∑ _X ∈ K, (3 : ℕ) := by simp [hK]
      _ ≤ _ := sum_le_sum h3
  have hlow : 10 ≤ ∑ X ∈ B, P.bridges T X := by
    have hins : insert Y K ⊆ B := insert_subset hYB hKB
    have hh : ∑ X ∈ insert Y K, P.bridges T X ≤ ∑ X ∈ B, P.bridges T X :=
      sum_le_sum_of_subset hins
    rw [sum_insert hYK] at hh
    omega
  have hhigh : ∑ X ∈ B, P.iDegree X ≤ 26 := by
    have hh := sum_congr (rfl : B = B) (fun X hx => P.high_degree_formula hd hmin (mem_filter.mp hx).1)
    rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter] at hh
    simp [hB] at hh
    have hbHi := card_le_card (inter_subset_right : B ∩ P.highEdges ⊆ P.highEdges)
    omega
  have hbudget := P.bridge_budget hT
  change (∑ U ∈ D, P.bridges T U) + (∑ X ∈ B, P.bridges T X) + B.card ≤
    ∑ X ∈ B, P.iDegree X at hbudget
  let Dlow := D \ P.highEdges
  have hdl : 6 ≤ Dlow.card := by
    have h := exclude_at_most_one D P.highEdges hH.le
    change D.card ≤ Dlow.card + 1 at h
    omega
  have hdall (U : Triple) (hu : U ∈ Dlow) : 2 ≤ P.bridges T U := by
    obtain ⟨huD,huH⟩ := mem_sdiff.mp hu
    have hU := (mem_filter.mp huD).1
    have hU5 := P.small_of_not_high hd hU huH
    by_contra! hh
    exact bad (P.finish_far hT huD (by omega) (by omega))
  have hdb : 2 * Dlow.card ≤ ∑ U ∈ D, P.bridges T U := P.sum_bad_bridges T Dlow sdiff_subset hdall
  omega

/-- The all-supported, maximum-degree-three band. The proof uses just the
    intersection graph and two finite averaging calculations, not a census. -/
theorem Pack.cut_le_two_of_z0_d3_analytic (P : Pack) (hz : P.z = 0) (hd : P.d = 3) :
    ∃ c : Cut, P.aawCount c ≤ 2 := by
  by_cases hs : ∃ T ∈ P.triples, P.iDegree T ≤ 3
  · obtain ⟨T,hT,ht⟩ := hs
    exact P.finish_small hd hT ht
  by_cases hf : ∃ T ∈ P.triples, P.iDegree T = 4
  · obtain ⟨T,hT,ht⟩ := hf
    exact P.finish_four hd hT ht
  apply P.finish_high hz hd
  intro X hx
  have hlo : ¬ P.iDegree X ≤ 3 := fun h => hs ⟨X,hx,h⟩
  have hne : P.iDegree X ≠ 4 := fun h => hf ⟨X,hx,h⟩
  omega

/-- Every 13-edge linear triple packing on 15 points has a seven-point side
    with at most two AAW triples. There are no external hypotheses. -/
theorem Pack.exists_cut_aawCount_le_two (P : Pack) : ∃ c : Cut, P.aawCount c ≤ 2 :=
  weakUniversal_of_z_zero_d_three Pack.cut_le_two_of_z0_d3_analytic P

end EFLF3.WeakCut
