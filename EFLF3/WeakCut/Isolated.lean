module

public import EFLF3.WeakCut.Model
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

namespace EFLF3.WeakCut

open Finset BigOperators

lemma Pack.triple_card (P : Pack) {e : Triple} (he : e ∈ P.triples) :
    e.card = 3 := P.card_each ⟨e, he⟩

lemma Pack.owner_unique (P : Pack) {e f q : Triple}
    (he : e ∈ P.triples) (hf : f ∈ P.triples)
    (hq : 2 ≤ q.card) (hqe : q ⊆ e) (hqf : q ⊆ f) : e = f := by
  by_contra hn
  have hh := P.linear ⟨e, he⟩ ⟨f, hf⟩ (fun h => hn (congrArg Subtype.val h))
  have hsub : q ⊆ e ∩ f := fun _ hx => mem_inter.mpr ⟨hqe hx, hqf hx⟩
  have hh' := card_le_card hsub
  change (e ∩ f).card ≤ 1 at hh
  omega

lemma Pack.triple_subset_support (P : Pack) {e : Triple} (he : e ∈ P.triples) :
    e ⊆ P.support := fun _ hx => mem_biUnion.mpr ⟨e, he, hx⟩

lemma Pack.card_support_add_z (P : Pack) : P.support.card + P.z = 15 := by
  have h := card_sdiff_add_card_eq_card (subset_univ P.support)
  simpa [Pack.z, Pack.isolated, Nat.add_comm] using h

lemma Pack.isolated_disjoint_support (P : Pack) : Disjoint P.isolated P.support := by
  rw [disjoint_left]
  exact fun _ hx => (mem_sdiff.mp hx).2

lemma Pack.support_at_least_ten (P : Pack) : 10 ≤ P.support.card := by
  let pairs : Triple → Finset Triple := powersetCard 2
  have hd : (↑P.triples : Set Triple).PairwiseDisjoint pairs := by
    rw [pairwiseDisjoint_iff]
    rintro e he f hf ⟨q, hq⟩
    obtain ⟨hqe, hqf⟩ := mem_inter.mp hq
    have h1 := mem_powersetCard.mp hqe
    have h2 := mem_powersetCard.mp hqf
    exact P.owner_unique he hf (le_of_eq h1.2.symm) h1.1 h2.1
  have hsub : P.triples.biUnion pairs ⊆ P.support.powersetCard 2 := by
    intro q hq
    obtain ⟨e, he, hqe⟩ := mem_biUnion.mp hq
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hqe
    exact mem_powersetCard.mpr ⟨hs.trans (P.triple_subset_support he), hc⟩
  have hc := card_le_card hsub
  rw [card_biUnion hd, card_powersetCard] at hc
  have hs : ∑ e ∈ P.triples, (pairs e).card = 39 := by
    calc
      _ = ∑ _e ∈ P.triples, (3 : ℕ) := by
        apply sum_congr rfl
        intro e he
        simp [pairs, card_powersetCard, P.triple_card he]
      _ = 39 := by simp [P.card_triples]
  rw [hs] at hc
  by_contra! hsmall
  have hmono := Nat.choose_le_choose 2 (show P.support.card ≤ 9 by omega)
  change P.support.card.choose 2 ≤ 36 at hmono
  omega

lemma Pack.z_le_five (P : Pack) : P.z ≤ 5 := by
  have h := P.support_at_least_ten
  have h' := P.card_support_add_z
  omega

lemma Cut.card_W (c : Cut) : c.W.card = 8 := by
  have h := card_sdiff_add_card_eq_card (subset_univ c.A)
  have hh : c.W.card + 7 = 15 := by simpa [Cut.W, c.card_A] using h
  omega

lemma Pack.aaw_inter_active (P : Pack) (B : Triple) {e : Triple} (he : e ∈ P.triples) :
    e ∩ (P.isolated ∪ B) = e ∩ B := by
  ext x
  constructor
  · rintro hx
    obtain ⟨hxe, hxu⟩ := mem_inter.mp hx
    rcases mem_union.mp hxu with hxi | hxB
    · exact (disjoint_left.mp P.isolated_disjoint_support hxi (P.triple_subset_support he hxe)).elim
    · exact mem_inter.mpr ⟨hxe, hxB⟩
  · rintro hx
    obtain ⟨hxe, hxB⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨hxe, mem_union_right _ hxB⟩

lemma Pack.make_cut (P : Pack) (B : Triple) (hB : B ⊆ P.support)
    (hc : P.z + B.card = 7) :
    ∃ c : Cut, c.A = P.isolated ∪ B := by
  have hd : Disjoint P.isolated B := P.isolated_disjoint_support.mono_right hB
  exact ⟨⟨_, (card_union_of_disjoint hd).trans hc⟩, rfl⟩

lemma Pack.cut_le_one_z_five (P : Pack) (hz : P.z = 5) :
    ∃ c : Cut, P.aawCount c ≤ 1 := by
  obtain ⟨B, hBs, hBc⟩ := exists_subset_card_eq (show 2 ≤ P.support.card from
    le_trans (by decide) P.support_at_least_ten)
  obtain ⟨c, hc⟩ := P.make_cut B hBs (by omega)
  refine ⟨c, ?_⟩
  apply card_le_one.mpr
  intro e he f hf
  obtain ⟨he', hea⟩ := mem_filter.mp he
  obtain ⟨hf', hfa⟩ := mem_filter.mp hf
  have heA : (e ∩ c.A).card = 2 := hea.1
  have hfA : (f ∩ c.A).card = 2 := hfa.1
  rw [hc, P.aaw_inter_active B he'] at heA
  rw [hc, P.aaw_inter_active B hf'] at hfA
  have heB : e ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
  have hfB : f ∩ B = B := eq_of_subset_of_card_le inter_subset_right (by omega)
  exact P.owner_unique he' hf' (by omega) (heB ▸ inter_subset_left) (hfB ▸ inter_subset_left)

lemma Pack.cut_no_aaw_z_four (P : Pack) (hz : P.z = 4) :
    ∃ c : Cut, P.aawCount c = 0 := by
  obtain ⟨T, hT⟩ := card_pos.mp (show 0 < P.triples.card by rw [P.card_triples]; decide)
  have hTc := P.triple_card hT
  obtain ⟨c, hc⟩ := P.make_cut T (P.triple_subset_support hT) (by omega)
  refine ⟨c, card_eq_zero.mpr ?_⟩
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he', hea⟩ := mem_filter.mp he
  have heA : (e ∩ c.A).card = 2 := hea.1
  rw [hc, P.aaw_inter_active T he'] at heA
  have hEq := P.owner_unique he' hT (q := e ∩ T) (by omega) inter_subset_left inter_subset_right
  subst e
  simp [hTc] at heA

/-- The triples incident with a point, used to count its shadow neighbors. -/
@[expose] def Pack.star (P : Pack) (x : Point) : Finset Triple := P.triples.filter (x ∈ ·)

@[expose] def Pack.neighbors (P : Pack) (x : Point) : Finset Point :=
  (P.star x).biUnion (fun e => e.erase x)

lemma Pack.mem_neighbors_iff (P : Pack) {x y : Point} :
    y ∈ P.neighbors x ↔ y ≠ x ∧ ∃ e ∈ P.triples, x ∈ e ∧ y ∈ e := by
  constructor
  · intro h
    obtain ⟨e, he, hy⟩ := mem_biUnion.mp h
    exact ⟨(mem_erase.mp hy).1, e, (mem_filter.mp he).1, (mem_filter.mp he).2,
      (mem_erase.mp hy).2⟩
  · rintro ⟨hy, e, he, hx, hye⟩
    exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hx⟩, mem_erase.mpr ⟨hy, hye⟩⟩

lemma Pack.neighbor_symm (P : Pack) {x y : Point} (h : y ∈ P.neighbors x) :
    x ∈ P.neighbors y := by
  obtain ⟨hne, e, he, hx, hy⟩ := P.mem_neighbors_iff.mp h
  exact P.mem_neighbors_iff.mpr ⟨hne.symm, e, he, hy, hx⟩

lemma Pack.card_neighbors (P : Pack) (x : Point) :
    (P.neighbors x).card = 2 * P.degree x := by
  have hd : (↑(P.star x) : Set Triple).PairwiseDisjoint (fun e => e.erase x) := by
    rw [pairwiseDisjoint_iff]
    rintro e he f hf ⟨y, hy⟩
    obtain ⟨he', hxe⟩ := mem_filter.mp he
    obtain ⟨hf', hxf⟩ := mem_filter.mp hf
    obtain ⟨hye, hyf⟩ := mem_inter.mp hy
    obtain ⟨hn, hye'⟩ := mem_erase.mp hye
    have hyf' := (mem_erase.mp hyf).2
    apply P.owner_unique he' hf' (q := {x,y})
    · simp [Ne.symm hn]
    · exact insert_subset hxe (singleton_subset_iff.mpr hye')
    · exact insert_subset hxf (singleton_subset_iff.mpr hyf')
  change ((P.star x).biUnion (fun e => e.erase x)).card = _
  rw [card_biUnion hd]
  calc
    _ = ∑ _e ∈ P.star x, (2 : ℕ) := by
      apply sum_congr rfl
      intro e he
      obtain ⟨he', hx⟩ := mem_filter.mp he
      rw [card_erase_of_mem hx, P.triple_card he']
    _ = _ := by simp [Pack.star, Pack.degree, Nat.mul_comm]

lemma Pack.neighbors_subset_support_erase (P : Pack) (x : Point) :
    P.neighbors x ⊆ P.support.erase x := by
  intro y hy
  obtain ⟨hne, e, he, _, hye⟩ := P.mem_neighbors_iff.mp hy
  exact mem_erase.mpr ⟨hne, P.triple_subset_support he hye⟩

lemma Pack.degree_le_five_of_support_twelve (P : Pack) (hs : P.support.card = 12)
    {x : Point} (hx : x ∈ P.support) : P.degree x ≤ 5 := by
  have hc := card_le_card (P.neighbors_subset_support_erase x)
  rw [P.card_neighbors, card_erase_of_mem hx, hs] at hc
  omega

lemma Pack.neighbors_inter_triple (P : Pack) {T : Triple} (hT : T ∈ P.triples)
    {x : Point} (hx : x ∈ T) : P.neighbors x ∩ T = T.erase x := by
  ext y
  constructor
  · intro hy
    exact mem_erase.mpr ⟨(P.mem_neighbors_iff.mp (mem_inter.mp hy).1).1, (mem_inter.mp hy).2⟩
  · intro hy
    obtain ⟨hn, hy'⟩ := mem_erase.mp hy
    exact mem_inter.mpr ⟨P.mem_neighbors_iff.mpr ⟨hn, T, hT, hx, hy'⟩, hy'⟩

/-- A weighted incidence sum can be read from either side. -/
lemma sum_weighted_incidence (S : Finset Point) (F : Finset Triple) (w : Point → ℕ) :
    (∑ e ∈ F, ∑ x ∈ e ∩ S, w x) =
      ∑ x ∈ S, (F.filter (x ∈ ·)).card * w x := by
  have H (e : Triple) : e ∩ S = S.filter (· ∈ e) := by
    ext x
    simp [and_comm]
  simp_rw [H, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  have hh : (∑ e ∈ F, if x ∈ e then w x else 0) = ∑ _e ∈ F.filter (x ∈ ·), w x :=
    (sum_filter (x ∈ ·) (fun _ : Triple => w x)).symm
  rw [hh]
  simp

lemma Pack.sum_degrees (P : Pack) : ∑ x ∈ P.support, P.degree x = 39 := by
  have h := sum_weighted_incidence P.support P.triples (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  change (∑ x ∈ P.support, (P.triples.filter (x ∈ ·)).card) = 39
  rw [← h]
  calc
    _ = ∑ _e ∈ P.triples, (3 : ℕ) := by
      apply sum_congr rfl
      intro e he
      rw [inter_eq_left.mpr (P.triple_subset_support he), P.triple_card he]
      rfl
    _ = 39 := by simp [P.card_triples]

lemma Pack.exists_sparse_triple_of_small_degree (P : Pack) (hs : P.support.card = 12)
    {x : Point} (hr : P.degree x ≤ 2) :
    ∃ T ∈ P.triples, x ∉ T ∧ (P.neighbors x ∩ T).card ≤ 1 := by
  by_contra! hn
  let N := P.neighbors x
  let I := P.star x
  let O := P.triples \ I
  have hIs : I ⊆ P.triples := filter_subset ..
  have hI : I.card = P.degree x := rfl
  have hO : O.card + P.degree x = 13 := by
    rw [← hI, ← P.card_triples]
    exact card_sdiff_add_card_eq_card hIs
  have hN : N.card = 2 * P.degree x := P.card_neighbors x
  let cost := fun e : Triple => (e ∩ N).card
  have htotal : ∑ e ∈ P.triples, cost e = ∑ y ∈ N, P.degree y := by
    have h := sum_weighted_incidence N P.triples (fun _ => 1)
    simpa [cost, Pack.degree, nsmul_eq_mul] using h
  have hupper : ∑ y ∈ N, P.degree y ≤ 10 * P.degree x := by
    calc
      _ ≤ ∑ _y ∈ N, (5 : ℕ) := by
        apply sum_le_sum
        intro y hy
        exact P.degree_le_five_of_support_twelve hs
          (mem_erase.mp (P.neighbors_subset_support_erase x hy)).2
      _ = _ := by simp [hN, Nat.mul_comm, Nat.mul_left_comm, ← Nat.mul_assoc]
  have hIcost : ∑ e ∈ I, cost e = 2 * P.degree x := by
    calc
      _ = ∑ _e ∈ I, (2 : ℕ) := by
        apply sum_congr rfl
        intro e he
        obtain ⟨he', hxe⟩ := mem_filter.mp he
        change (e ∩ P.neighbors x).card = 2
        rw [inter_comm, P.neighbors_inter_triple he' hxe, card_erase_of_mem hxe,
          P.triple_card he']
      _ = _ := by simp [hI, Nat.mul_comm]
  have hOcost : 2 * O.card ≤ ∑ e ∈ O, cost e := by
    calc
      _ = ∑ _e ∈ O, (2 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro e he
        obtain ⟨he', hnot⟩ := mem_sdiff.mp he
        have hx : x ∉ e := fun hx => hnot (mem_filter.mpr ⟨he', hx⟩)
        simpa [cost, N, inter_comm] using Nat.succ_le_of_lt (hn e he' hx)
  have hadd : ∑ e ∈ O, cost e + ∑ e ∈ I, cost e = ∑ e ∈ P.triples, cost e :=
    sum_sdiff hIs
  omega

lemma Pack.exists_low_degree_sum_triple (P : Pack) (hs : P.support.card = 12)
    (hmin : ∀ x ∈ P.support, 3 ≤ P.degree x) :
    ∃ T ∈ P.triples, (∑ x ∈ T, P.degree x) ≤ 10 := by
  have hweight := sum_weighted_incidence P.support P.triples P.degree
  have H (e : Triple) (he : e ∈ P.triples) : e ∩ P.support = e :=
    inter_eq_left.mpr (P.triple_subset_support he)
  rw [sum_congr rfl (fun e he => congrArg (fun u => ∑ x ∈ u, P.degree x) (H e he))]
    at hweight
  change (∑ e ∈ P.triples, ∑ x ∈ e, P.degree x) =
    ∑ x ∈ P.support, P.degree x * P.degree x at hweight
  have hsq : (∑ x ∈ P.support, P.degree x * P.degree x) + 180 ≤ 312 := by
    calc
      _ = ∑ x ∈ P.support, (P.degree x * P.degree x + 15) := by
        rw [sum_add_distrib]
        simp [hs]
      _ ≤ ∑ x ∈ P.support, 8 * P.degree x := by
        apply sum_le_sum
        intro x hx
        have hlo := hmin x hx
        have hhi := P.degree_le_five_of_support_twelve hs hx
        have ht : P.degree x = 3 ∨ P.degree x = 4 ∨ P.degree x = 5 := by omega
        rcases ht with ht | ht | ht <;> rw [ht] ; decide
      _ = 312 := by rw [← mul_sum, P.sum_degrees]; decide
  by_contra! hn
  have hlarge : 143 ≤ ∑ T ∈ P.triples, ∑ x ∈ T, P.degree x := by
    calc
      143 = ∑ _T ∈ P.triples, (11 : ℕ) := by simp [P.card_triples]
      _ ≤ _ := sum_le_sum (fun T hT => Nat.succ_le_of_lt (hn T hT))
  omega

lemma Pack.sum_neighbors_cross (P : Pack) (S T : Finset Point) :
    (∑ x ∈ S, (P.neighbors x ∩ T).card) = ∑ y ∈ T, (P.neighbors y ∩ S).card := by
  have h (x : Point) (U : Finset Point) : (P.neighbors x ∩ U).card =
      ∑ y ∈ U, if y ∈ P.neighbors x then 1 else 0 := by
    have hEq : P.neighbors x ∩ U = U.filter (· ∈ P.neighbors x) := by
      ext y
      simp [and_comm]
    rw [hEq, card_eq_sum_ones, sum_filter]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  have hs : y ∈ P.neighbors x ↔ x ∈ P.neighbors y := ⟨P.neighbor_symm, P.neighbor_symm⟩
  simp only [hs]

lemma Pack.exists_sparse_outside_of_low_sum (P : Pack) (hs : P.support.card = 12)
    {T : Triple} (hT : T ∈ P.triples) (hsmall : (∑ x ∈ T, P.degree x) ≤ 10) :
    ∃ x ∈ P.support, x ∉ T ∧ (P.neighbors x ∩ T).card ≤ 1 := by
  let U := P.support \ T
  have hTc := P.triple_card hT
  have hUc : U.card = 9 := by
    rw [show U = P.support \ T from rfl, card_sdiff_of_subset (P.triple_subset_support hT), hs, hTc]
  have hcost (y : Point) (hy : y ∈ T) : (P.neighbors y ∩ U).card + 2 = 2 * P.degree y := by
    have hEq : P.neighbors y ∩ U = P.neighbors y \ T := by
      ext x
      constructor
      · rintro hx
        exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1, (mem_sdiff.mp (mem_inter.mp hx).2).2⟩
      · rintro hx
        obtain ⟨hn, ht⟩ := mem_sdiff.mp hx
        exact mem_inter.mpr ⟨hn, mem_sdiff.mpr ⟨
          (mem_erase.mp (P.neighbors_subset_support_erase y hn)).2, ht⟩⟩
    have hh := card_inter_add_card_sdiff (P.neighbors y) T
    rw [P.neighbors_inter_triple hT hy, card_erase_of_mem hy, hTc, P.card_neighbors] at hh
    rw [hEq]
    omega
  have htot : (∑ y ∈ T, (P.neighbors y ∩ U).card) + 6 = 2 * (∑ y ∈ T, P.degree y) := by
    calc
      _ = ∑ y ∈ T, ((P.neighbors y ∩ U).card + 2) := by rw [sum_add_distrib]; simp [hTc]
      _ = ∑ y ∈ T, 2 * P.degree y := sum_congr rfl hcost
      _ = _ := (mul_sum ..).symm
  by_contra! hn
  have hlow : 18 ≤ ∑ x ∈ U, (P.neighbors x ∩ T).card := by
    calc
      18 = ∑ _x ∈ U, (2 : ℕ) := by simp [hUc]
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        obtain ⟨hxS, hxT⟩ := mem_sdiff.mp hx
        exact Nat.succ_le_of_lt (hn x hxS hxT)
  rw [P.sum_neighbors_cross] at hlow
  omega

lemma Pack.exists_sparse_z_three (P : Pack) (hz : P.z = 3) :
    ∃ T ∈ P.triples, ∃ x ∈ P.support, x ∉ T ∧ (P.neighbors x ∩ T).card ≤ 1 := by
  have hs : P.support.card = 12 := by have h := P.card_support_add_z; omega
  by_cases hmin : ∀ x ∈ P.support, 3 ≤ P.degree x
  · obtain ⟨T, hT, hsmall⟩ := P.exists_low_degree_sum_triple hs hmin
    exact ⟨T, hT, P.exists_sparse_outside_of_low_sum hs hT hsmall⟩
  · push Not at hmin
    obtain ⟨x, hx, hdeg⟩ := hmin
    obtain ⟨T, hT, hxT, hN⟩ := P.exists_sparse_triple_of_small_degree hs (by omega : P.degree x ≤ 2)
    exact ⟨T, hT, x, hx, hxT, hN⟩

lemma Pack.cut_le_one_z_three (P : Pack) (hz : P.z = 3) :
    ∃ c : Cut, P.aawCount c ≤ 1 := by
  obtain ⟨T, hT, x, hx, hxT, hN⟩ := P.exists_sparse_z_three hz
  have hTs := P.triple_subset_support hT
  have hTc := P.triple_card hT
  let B := insert x T
  have hBc : B.card = 4 := by simp [B, hxT, hTc]
  have hBs : B ⊆ P.support := insert_subset hx hTs
  obtain ⟨c, hc⟩ := P.make_cut B hBs (by omega)
  have witness (e : Triple) (he : e ∈ P.aaw c) :
      e ∈ P.triples ∧ x ∈ e ∧ ∃ y ∈ P.neighbors x ∩ T, y ∈ e := by
    obtain ⟨he', hea⟩ := mem_filter.mp he
    have heA : (e ∩ c.A).card = 2 := hea.1
    rw [hc, P.aaw_inter_active B he'] at heA
    have hxE : x ∈ e := by
      by_contra hxE
      have hsub : e ∩ B ⊆ T := by
        intro y hy
        obtain ⟨hye, hyB⟩ := mem_inter.mp hy
        rcases mem_insert.mp hyB with heq | hyT
        · exact (hxE (heq ▸ hye)).elim
        · exact hyT
      have heq := P.owner_unique he' hT (q := e ∩ B) (by omega) inter_subset_left hsub
      subst e
      rw [inter_eq_left.mpr (subset_insert ..), hTc] at heA
      omega
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.mp (show 1 < (e ∩ B).card by omega)
    have candidate : ∃ y ∈ e ∩ B, y ≠ x := by
      by_cases hax : a = x
      · exact ⟨b, hb, fun hbx => hab (hax.trans hbx.symm)⟩
      · exact ⟨a, ha, hax⟩
    obtain ⟨y, hy, hyx⟩ := candidate
    obtain ⟨hye, hyB⟩ := mem_inter.mp hy
    have hyT := (mem_insert.mp hyB).resolve_left hyx
    have hyN := P.mem_neighbors_iff.mpr ⟨hyx, e, he', hxE, hye⟩
    exact ⟨he', hxE, y, mem_inter.mpr ⟨hyN, hyT⟩, hye⟩
  refine ⟨c, card_le_one.mpr ?_⟩
  intro e he f hf
  obtain ⟨he', hxe, y, hyN, hye⟩ := witness e he
  obtain ⟨hf', hxf, y', hyN', hyf⟩ := witness f hf
  have heq := card_le_one.mp hN y hyN y' hyN'
  subst y'
  have hne := (P.mem_neighbors_iff.mp (mem_inter.mp hyN).1).1
  apply P.owner_unique he' hf' (q := {x, y})
  · simp [Ne.symm hne]
  · exact insert_subset hxe (singleton_subset_iff.mpr hye)
  · exact insert_subset hxf (singleton_subset_iff.mpr hyf)

/-- The purely analytic slice, with the stronger bound of one AAW triple.
    The proof does not use SAT certificates or enumerate incidence classes. -/
theorem Pack.cut_le_one_of_three_le_z (P : Pack) (hz : 3 ≤ P.z) :
    ∃ c : Cut, P.aawCount c ≤ 1 := by
  have hmax := P.z_le_five
  have hcases : P.z = 3 ∨ P.z = 4 ∨ P.z = 5 := by omega
  rcases hcases with h3 | h4 | h5
  · exact P.cut_le_one_z_three h3
  · obtain ⟨c, hc⟩ := P.cut_no_aaw_z_four h4
    exact ⟨c, by omega⟩
  · exact P.cut_le_one_z_five h5

/-- The `z ≥ 3` part of the weak universal cut statement. -/
theorem Pack.weak_cut_of_three_le_z (P : Pack) (hz : 3 ≤ P.z) :
    ∃ c : Cut, P.aawCount c ≤ 2 := by
  obtain ⟨c, hc⟩ := P.cut_le_one_of_three_le_z hz
  exact ⟨c, by omega⟩

end EFLF3.WeakCut
