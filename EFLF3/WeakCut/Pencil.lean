module

public import EFLF3.WeakCut.Isolated

@[expose] public section

namespace EFLF3.WeakCut

open Finset BigOperators

/-- A pencil has a centre of maximum degree. Its petals are the two-point
    sets obtained by deleting the centre from all triples on it. -/
def Pack.petals (P : Pack) (o : Point) : Finset (Finset Point) :=
  (P.star o).image (·.erase o)

def Pack.pencilFree (P : Pack) (o : Point) : Finset Point :=
  (P.support.erase o) \ P.neighbors o

lemma Pack.exists_max_center (P : Pack) : ∃ o : Point, P.degree o = P.d := by
  have hu : (univ : Finset Point).Nonempty := ⟨0, mem_univ _⟩
  obtain ⟨o, _, ho⟩ := Finset.sup_mem_of_nonempty (f := P.degree) hu
  exact ⟨o, ho⟩

lemma Pack.erase_center_inj (P : Pack) (o : Point) :
    Set.InjOn (fun e : Triple => e.erase o) (↑(P.star o) : Set Triple) := by
  intro e he f hf hef
  have he' := (mem_filter.mp (show e ∈ P.star o from he)).2
  have hf' := (mem_filter.mp (show f ∈ P.star o from hf)).2
  calc
    e = insert o (e.erase o) := (insert_erase he').symm
    _ = insert o (f.erase o) := congrArg (insert o) hef
    _ = f := insert_erase hf'

lemma Pack.card_petals (P : Pack) (o : Point) : (P.petals o).card = P.degree o :=
  card_image_of_injOn (P.erase_center_inj o)

lemma Pack.card_petal (P : Pack) {o : Point} {p : Finset Point} (hp : p ∈ P.petals o) :
    p.card = 2 := by
  obtain ⟨e, he, rfl⟩ := mem_image.mp hp
  obtain ⟨he', ho⟩ := mem_filter.mp he
  rw [card_erase_of_mem ho, P.triple_card he']

lemma Pack.petal_disjoint (P : Pack) (o : Point) :
    (↑(P.petals o) : Set (Finset Point)).Pairwise Disjoint := by
  intro p hp q hq hne
  obtain ⟨e, he, rfl⟩ := mem_image.mp (show p ∈ P.petals o from hp)
  obtain ⟨f, hf, rfl⟩ := mem_image.mp (show q ∈ P.petals o from hq)
  rw [disjoint_left]
  intro x hxe hxf
  obtain ⟨he', hoe⟩ := mem_filter.mp he
  obtain ⟨hf', hof⟩ := mem_filter.mp hf
  obtain ⟨hxo, hxe'⟩ := mem_erase.mp hxe
  have hxf' := (mem_erase.mp hxf).2
  have heq : e = f := P.owner_unique he' hf' (q := {o, x}) (by simp [Ne.symm hxo])
    (insert_subset hoe (singleton_subset_iff.mpr hxe'))
    (insert_subset hof (singleton_subset_iff.mpr hxf'))
  exact hne (congrArg (·.erase o) heq)

lemma Pack.petals_union (P : Pack) (o : Point) :
    (P.petals o).biUnion id = P.neighbors o := by
  ext x
  constructor
  · intro hx
    obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hp
    exact mem_biUnion.mpr ⟨e, he, hxp⟩
  · intro hx
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨e.erase o, mem_image.mpr ⟨e, he, rfl⟩, hxe⟩

lemma Pack.card_pencil_free (P : Pack) {o : Point} (ho : o ∈ P.support) :
    (P.pencilFree o).card + 2 * P.degree o + 1 + P.z = 15 := by
  have h := card_sdiff_add_card_eq_card (P.neighbors_subset_support_erase o)
  rw [P.card_neighbors, card_erase_of_mem ho] at h
  have hs := P.card_support_add_z
  have hp := P.support_at_least_ten
  change (P.pencilFree o).card + _ = _ at h
  omega

/-- An off-centre triple cannot contain two points from any one petal. -/
lemma Pack.offcenter_meets_petal_at_most_one (P : Pack) {o : Point} {e : Triple}
    (he : e ∈ P.triples) (hoe : o ∉ e) {p : Finset Point} (hp : p ∈ P.petals o) :
    (e ∩ p).card ≤ 1 := by
  obtain ⟨f, hf, rfl⟩ := mem_image.mp hp
  obtain ⟨hf', hof⟩ := mem_filter.mp hf
  by_contra! h
  have hsub : e ∩ f.erase o ⊆ f := inter_subset_right.trans (erase_subset ..)
  have heq := P.owner_unique he hf' (q := e ∩ f.erase o) (by omega) inter_subset_left hsub
  exact hoe (heq ▸ hof)

/-- A rational average strictly below three guarantees an integer score at
    most two. The bound is written after clearing the denominator. -/
lemma exists_aaw_le_two_of_total_lt (P : Pack) (F : Finset (Finset Point))
    (hF : ∀ A ∈ F, A.card = 7)
    (ht : (∑ A ∈ F, (P.triples.filter (fun e => (e ∩ A).card = 2)).card) < 3 * F.card) :
    ∃ c : Cut, P.aawCount c ≤ 2 := by
  by_contra! hn
  have hlow : 3 * F.card ≤ ∑ A ∈ F, (P.triples.filter (fun e => (e ∩ A).card = 2)).card := by
    calc
      _ = ∑ _A ∈ F, (3 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro A hA
        let c : Cut := ⟨A, hF A hA⟩
        have hle : P.aaw c ⊆ P.triples.filter (fun e => (e ∩ A).card = 2) := by
          intro e he
          obtain ⟨he', h⟩ := mem_filter.mp he
          exact mem_filter.mpr ⟨he', h.1⟩
        exact le_trans (Nat.succ_le_of_lt (hn c)) (card_le_card hle)
  omega

def Pack.nonPencil (P : Pack) (o : Point) : Finset Triple := P.triples \ P.star o

def Pack.tipCount (P : Pack) (o : Point) (e : Triple) : ℕ := (e ∩ P.neighbors o).card

def Pack.profile (P : Pack) (o : Point) (j : ℕ) : ℕ :=
  ((P.nonPencil o).filter (fun e => P.tipCount o e = j)).card

lemma Pack.mem_nonPencil (P : Pack) {o : Point} {e : Triple} :
    e ∈ P.nonPencil o ↔ e ∈ P.triples ∧ o ∉ e := by
  unfold Pack.nonPencil Pack.star
  simp only [mem_sdiff, mem_filter]
  tauto

lemma Pack.card_nonPencil (P : Pack) (o : Point) :
    (P.nonPencil o).card = 13 - P.degree o := by
  rw [Pack.nonPencil, Pack.star, card_sdiff_of_subset (filter_subset ..), P.card_triples]
  rfl

lemma Pack.tipCount_le_three (P : Pack) {o : Point} {e : Triple} (he : e ∈ P.nonPencil o) :
    P.tipCount o e ≤ 3 := by
  rw [← P.triple_card (P.mem_nonPencil.mp he).1]
  exact card_le_card inter_subset_left

lemma Pack.offcenter_split (P : Pack) {o : Point} {e : Triple} (he : e ∈ P.nonPencil o) :
    P.tipCount o e + (e ∩ P.pencilFree o).card = 3 := by
  obtain ⟨he', ho⟩ := P.mem_nonPencil.mp he
  have hEq : e ∩ P.pencilFree o = e \ P.neighbors o := by
    ext x
    constructor
    · intro hx
      exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1, (mem_sdiff.mp (mem_inter.mp hx).2).2⟩
    · intro hx
      obtain ⟨hx', hn⟩ := mem_sdiff.mp hx
      have hne : x ≠ o := fun h => ho (h ▸ hx')
      exact mem_inter.mpr ⟨hx', mem_sdiff.mpr ⟨
        mem_erase.mpr ⟨hne, P.triple_subset_support he' hx'⟩, hn⟩⟩
  rw [hEq, Pack.tipCount, card_inter_add_card_sdiff, P.triple_card he']

lemma Pack.profile_total (P : Pack) (o : Point) :
    P.profile o 0 + P.profile o 1 + P.profile o 2 + P.profile o 3 = 13 - P.degree o := by
  have hsum := sum_card_fiberwise_eq_card_filter (P.nonPencil o) (range 4) (P.tipCount o)
  have hf : ((P.nonPencil o).filter (fun e => P.tipCount o e ∈ range 4)) = P.nonPencil o :=
    filter_eq_self.mpr (fun e he => mem_range.mpr (Nat.lt_succ_of_le (P.tipCount_le_three he)))
  rw [hf, P.card_nonPencil] at hsum
  simp only [sum_range_succ, sum_range_zero, zero_add, Pack.profile] at hsum ⊢
  exact hsum

lemma Pack.profile_unavailable (P : Pack) (o : Point) (j : ℕ)
    (hj : 3 > j + (P.pencilFree o).card) : P.profile o j = 0 := by
  apply card_eq_zero.mpr
  apply filter_eq_empty_iff.mpr
  intro e he hej
  have hh := P.offcenter_split he
  have hle : (e ∩ P.pencilFree o).card ≤ (P.pencilFree o).card := card_le_card inter_subset_right
  omega

lemma Pack.sum_offcenter_tips (P : Pack) (o : Point) :
    (∑ e ∈ P.nonPencil o, P.tipCount o e) =
      P.profile o 1 + 2 * P.profile o 2 + 3 * P.profile o 3 := by
  have h := sum_fiberwise_of_maps_to (t := range 4) (g := P.tipCount o)
    (s := P.nonPencil o) (fun e he => mem_range.mpr (Nat.lt_succ_of_le (P.tipCount_le_three he)))
    (P.tipCount o)
  rw [← h]
  have hf (j : ℕ) : (∑ e ∈ (P.nonPencil o).filter (fun e => P.tipCount o e = j), P.tipCount o e)
      = P.profile o j * j := by
    calc
      _ = ∑ _e ∈ (P.nonPencil o).filter (fun e => P.tipCount o e = j), j :=
        sum_congr rfl (fun e he => (mem_filter.mp he).2)
      _ = _ := by simp [Pack.profile]
  simp only [hf, sum_range_succ, sum_range_zero, zero_add, Nat.mul_zero, Nat.mul_one]
  omega

/-- The total number of tip appearances in off-centre triples is bounded by
    the remaining degrees at the `2d` tips. -/
lemma Pack.sum_offcenter_tips_le (P : Pack) (o : Point) :
    (∑ e ∈ P.nonPencil o, P.tipCount o e) ≤ 2 * P.degree o * (P.d - 1) := by
  have H := sum_weighted_incidence (P.neighbors o) (P.nonPencil o) (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at H
  change (∑ e ∈ P.nonPencil o, P.tipCount o e) =
    ∑ x ∈ P.neighbors o, ((P.nonPencil o).filter (x ∈ ·)).card at H
  rw [H]
  calc
    _ ≤ ∑ _x ∈ P.neighbors o, (P.d - 1) := by
      apply sum_le_sum
      intro x hx
      obtain ⟨_, e, he, hoe, hxe⟩ := P.mem_neighbors_iff.mp hx
      have hm : e ∈ (P.triples.filter (x ∈ ·)) := mem_filter.mpr ⟨he, hxe⟩
      have hsub : ((P.nonPencil o).filter (x ∈ ·)) ⊆ (P.triples.filter (x ∈ ·)).erase e := by
        intro f hf
        obtain ⟨hf', hxf⟩ := mem_filter.mp hf
        obtain ⟨hfT, hnof⟩ := P.mem_nonPencil.mp hf'
        exact mem_erase.mpr ⟨fun h => hnof (h ▸ hoe), mem_filter.mpr ⟨hfT, hxf⟩⟩
      have hle := card_le_card hsub
      rw [card_erase_of_mem hm] at hle
      have hmax : P.degree x ≤ P.d := le_sup (mem_univ x)
      change _ ≤ P.degree x - 1 at hle
      omega
    _ = _ := by simp [P.card_neighbors]

lemma Pack.free_incidence_bounds (P : Pack) (o : Point) :
    let k := (P.pencilFree o).card
    let m := 3 * (13 - P.degree o)
    let J := P.profile o 1 + 2 * P.profile o 2 + 3 * P.profile o 3
    k + J ≤ m ∧ m ≤ P.d * k + J := by
  let U := P.pencilFree o
  let F := P.nonPencil o
  have H := sum_weighted_incidence U F (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one] at H
  have hbyPoint : (∑ e ∈ F, (e ∩ U).card) = ∑ x ∈ U, P.degree x := by
    rw [show (∑ e ∈ F, (e ∩ U).card) = ∑ x ∈ U, (F.filter (x ∈ ·)).card from H]
    apply sum_congr rfl
    intro x hx
    congr 1
    ext e
    constructor
    · intro he
      obtain ⟨he', hxe⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨(P.mem_nonPencil.mp he').1, hxe⟩
    · intro he
      obtain ⟨he', hxe⟩ := mem_filter.mp he
      have ho : o ∉ e := by
        intro hoe
        have hne := (mem_erase.mp (mem_sdiff.mp hx).1).1
        exact (mem_sdiff.mp hx).2 (P.mem_neighbors_iff.mpr ⟨hne, e, he', hoe, hxe⟩)
      exact mem_filter.mpr ⟨P.mem_nonPencil.mpr ⟨he', ho⟩, hxe⟩
  have hleft : U.card ≤ ∑ x ∈ U, P.degree x := by
    rw [card_eq_sum_ones]
    apply sum_le_sum
    intro x hx
    have hxs := (mem_erase.mp (mem_sdiff.mp hx).1).2
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hxs
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hxe⟩⟩
  have hright : (∑ x ∈ U, P.degree x) ≤ P.d * U.card := by
    calc
      _ ≤ ∑ _x ∈ U, P.d := sum_le_sum (fun x _ => le_sup (mem_univ x))
      _ = _ := by simp [Nat.mul_comm]
  have htotal : (∑ e ∈ F, P.tipCount o e) + (∑ e ∈ F, (e ∩ U).card) =
      3 * (13 - P.degree o) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _e ∈ F, (3 : ℕ) := sum_congr rfl (fun _ he => P.offcenter_split he)
      _ = _ := by simp [F, P.card_nonPencil, Nat.mul_comm]
  have ht := P.sum_offcenter_tips o
  change (∑ e ∈ F, P.tipCount o e) = _ at ht
  rw [ht, hbyPoint] at htotal
  dsimp only
  change U.card + _ ≤ _ ∧ _ ≤ P.d * U.card + _
  omega

end EFLF3.WeakCut
