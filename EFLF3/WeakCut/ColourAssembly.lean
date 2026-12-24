module

public import EFLF3.Model
public import EFLF3.WeakCut.ColourMatrixV3
public import EFLF3.WeakCut.ColourBandsR1
public import EFLF3.WeakCut.Z0D3Analytic

@[expose] public section

namespace EFLF3.WeakCut

/-- Complete the triple pack by adding exactly the uncovered pairs. -/
def Pack.complete (P : Pack) : EFLF3.LinearSpace where
  lines := P.triples ∪ ((Finset.univ.powersetCard 2).filter
    fun L => ¬ ∃ e ∈ P.triples, L ⊆ e)
  line_card_min := by
    intro L hL
    rcases Finset.mem_union.mp hL with hL | hL
    · rw [P.card_each ⟨L, hL⟩]; decide
    · have hk := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hL).1).2
      omega
  pair_exists := by
    intro x y hxy
    by_cases H : ∃ e ∈ P.triples, ({x, y} : Finset Point) ⊆ e
    · obtain ⟨e, he, hs⟩ := H
      exact ⟨e, Finset.mem_union_left _ he, hs (by simp), hs (by simp)⟩
    · refine ⟨{x, y}, Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨?_, H⟩),
        by simp, by simp⟩
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hxy⟩
  pair_unique := by
    intro x y L M hxy hL hM hxL hqxL hxM hqxM
    have hsubL : ({x, y} : Finset Point) ⊆ L := Finset.insert_subset_iff.mpr ⟨hxL, Finset.singleton_subset_iff.mpr hqxL⟩
    have hsubM : ({x, y} : Finset Point) ⊆ M := Finset.insert_subset_iff.mpr ⟨hxM, Finset.singleton_subset_iff.mpr hqxM⟩
    have cardXY : ({x, y} : Finset Point).card = 2 := Finset.card_pair hxy
    rcases Finset.mem_union.mp hL with hL | hL <;> rcases Finset.mem_union.mp hM with hM | hM
    · by_contra hne
      have h₁ := P.linear ⟨L, hL⟩ ⟨M, hM⟩ (by simpa using hne)
      have h₂ := Finset.card_le_card (show ({x, y} : Finset Point) ⊆ L ∩ M from fun _ hz =>
        Finset.mem_inter.mpr ⟨hsubL hz, hsubM hz⟩)
      change (L ∩ M).card ≤ 1 at h₁
      omega
    · have hM' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hM).1).2
      have eqM := Finset.eq_of_subset_of_card_le hsubM (by omega)
      exact False.elim ((Finset.mem_filter.mp hM).2 ⟨L, hL, eqM ▸ hsubL⟩)
    · have hL' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hL).1).2
      have eqL := Finset.eq_of_subset_of_card_le hsubL (by omega)
      exact False.elim ((Finset.mem_filter.mp hL).2 ⟨M, hM, eqL ▸ hsubM⟩)
    · have hL' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hL).1).2
      have hM' := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hM).1).2
      exact (Finset.eq_of_subset_of_card_le hsubL (by omega)).symm.trans
        (Finset.eq_of_subset_of_card_le hsubM (by omega))

theorem Cut.card_inter_A_add_W (c : Cut) (e : Triple) :
    (e ∩ c.A).card + (e ∩ c.W).card = e.card := by
  have eq : e ∩ c.W = e \ c.A := by ext x; simp [Cut.W]
  rw [eq, Finset.card_inter_add_card_sdiff]

/-- The four bins q,h,r,p correspond to 0,1,2,3 points in A, respectively. -/
def Pack.byACard (P : Pack) (c : Cut) (i : ℕ) : Finset Triple :=
  P.triples.filter fun e => (e ∩ c.A).card = i

abbrev Pack.q (P : Pack) (c : Cut) := (P.byACard c 0).card
abbrev Pack.h (P : Pack) (c : Cut) := (P.byACard c 1).card
abbrev Pack.r (P : Pack) (c : Cut) := P.aawCount c
abbrev Pack.p (P : Pack) (c : Cut) := (P.byACard c 3).card

theorem Pack.aaw_eq_byACard (P : Pack) (c : Cut) : P.aaw c = P.byACard c 2 := by
  ext e
  simp only [Pack.aaw, Pack.byACard, Finset.mem_filter, Cut.IsAAW]
  constructor
  · tauto
  · rintro ⟨he, ha⟩
    have hc := P.card_each ⟨e, he⟩
    have ht := c.card_inter_A_add_W e
    exact ⟨he, ha, by change e.card = 3 at hc; omega⟩

theorem Pack.tally (P : Pack) (c : Cut) : P.p c + P.q c + P.h c + P.r c = 13 := by
  let B := P.byACard c
  have hsplit : B 3 ∪ B 0 ∪ B 1 ∪ B 2 = P.triples := by
    ext e
    simp only [B, Pack.byACard, Finset.mem_union, Finset.mem_filter]
    constructor
    · tauto
    · intro he
      have hl : (e ∩ c.A).card ≤ 3 := calc
        _ ≤ e.card := Finset.card_le_card Finset.inter_subset_left
        _ = 3 := P.card_each ⟨e, he⟩
      have hb : (e ∩ c.A).card = 0 ∨ (e ∩ c.A).card = 1 ∨
          (e ∩ c.A).card = 2 ∨ (e ∩ c.A).card = 3 := by omega
      tauto
  have hb : ∀ i j, i ≠ j → Disjoint (B i) (B j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro e he hf
    exact hij ((Finset.mem_filter.mp he).2.symm.trans (Finset.mem_filter.mp hf).2)
  have hd0 := hb 3 0 (by decide)
  have hd1 : Disjoint (B 3 ∪ B 0) (B 1) :=
    Finset.disjoint_union_left.mpr ⟨hb 3 1 (by decide), hb 0 1 (by decide)⟩
  have hd2 : Disjoint (B 3 ∪ B 0 ∪ B 1) (B 2) := Finset.disjoint_union_left.mpr
    ⟨Finset.disjoint_union_left.mpr ⟨hb 3 2 (by decide), hb 0 2 (by decide)⟩,
      hb 1 2 (by decide)⟩
  have hc := congrArg Finset.card hsplit
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
    Finset.card_union_of_disjoint hd0, P.card_triples] at hc
  change (P.byACard c 3).card + (P.byACard c 0).card + (P.byACard c 1).card + (P.aaw c).card = 13
  rw [P.aaw_eq_byACard]
  exact hc

def Pack.row (P : Pack) (c : Cut) (a : Point) : ℕ :=
  ((P.byACard c 1).filter (a ∈ ·)).card

def Pack.pureARow (P : Pack) (c : Cut) (a : Point) : ℕ :=
  ((P.byACard c 3).filter (a ∈ ·)).card

def Pack.k (P : Pack) (c : Cut) : ℕ := ∑ a ∈ c.A, (P.row c a - 1)

/-- Every AWW contributes to exactly one A row. -/
theorem Pack.sum_rows (P : Pack) (c : Cut) : ∑ a ∈ c.A, P.row c a = P.h c := by
  classical
  have anchor (e : Triple) (he : e ∈ P.byACard c 1) : ∃ a, e ∩ c.A = {a} :=
    Finset.card_eq_one.mp ((Finset.mem_filter.mp he).2)
  let f (e : Triple) : Point := if he : e ∈ P.byACard c 1 then (anchor e he).choose else 0
  have f_eq (e : Triple) (he : e ∈ P.byACard c 1) : e ∩ c.A = {f e} := by
    simpa [f, he] using (anchor e he).choose_spec
  have maps : ((P.byACard c 1 : Finset Triple) : Set Triple).MapsTo f (c.A : Set Point) := by
    intro e he
    change e ∈ P.byACard c 1 at he
    change f e ∈ c.A
    exact (Finset.mem_inter.mp (by rw [f_eq e he]; simp)).2
  rw [show P.h c = (P.byACard c 1).card from rfl, Finset.card_eq_sum_card_fiberwise maps]
  apply Finset.sum_congr rfl
  intro a ha
  unfold Pack.row
  congr 1
  ext e
  simp only [Finset.mem_filter]
  refine and_congr_right (fun he => ?_)
  constructor
  · intro hea
    have hm : a ∈ e ∩ c.A := Finset.mem_inter.mpr ⟨hea, ha⟩
    simpa [f_eq e he, eq_comm] using hm
  · intro hfe
    have hm : a ∈ e ∩ c.A := by simp [f_eq e he, hfe]
    exact (Finset.mem_inter.mp hm).1

/-- The excess used in the Lean predicate is exactly the excess in the inventory. -/
theorem Pack.k_add_occupied (P : Pack) (c : Cut) :
    P.k c + (c.A.filter (fun a => 0 < P.row c a)).card = P.h c := by
  rw [Pack.k, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib, ← P.sum_rows]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : 0 < P.row c a <;> simp [ha] <;> omega

theorem Pack.k_eq_h_sub_occupied (P : Pack) (c : Cut) :
    P.k c = P.h c - (c.A.filter (fun a => 0 < P.row c a)).card := by
  have h := P.k_add_occupied c
  omega

def Pack.rowProfile (P : Pack) (c : Cut) : Multiset ℕ :=
  c.A.val.map (P.row c)

def Pack.capped (P : Pack) (c : Cut) : Prop :=
  ∀ a ∈ c.A, P.row c a ≤ 2 + P.pureARow c a

/-- Exact number of A endpoints of reverse crossings in occupied AWW rows. -/
def Pack.touched (P : Pack) (c : Cut) : ℕ :=
  ((c.A ∩ (P.aaw c).biUnion id).filter fun a => 0 < P.row c a).card

/-- The two actual exceptional triples (not just their A projections). -/
def Pack.PairType (P : Pack) (c : Cut) (s : IntersectionType) : Prop :=
  ∃ e ∈ P.aaw c, ∃ f ∈ P.aaw c, e ≠ f ∧
    match s with
    | .disjoint => e ∩ f = ∅
    | .aCommon => ∃ x ∈ c.A, e ∩ f = {x}
    | .wCommon => ∃ x ∈ c.W, e ∩ f = {x}

theorem Pack.exists_pairType (P : Pack) (c : Cut) (hr : P.r c = 2) :
    ∃ s, P.PairType c s := by
  obtain ⟨e, f, hef, hp⟩ := Finset.card_eq_two.mp hr
  have he : e ∈ P.aaw c := by simp [hp]
  have hf : f ∈ P.aaw c := by simp [hp]
  have hl := P.linear ⟨e, (Finset.mem_filter.mp he).1⟩ ⟨f, (Finset.mem_filter.mp hf).1⟩
    (by simpa using hef)
  change (e ∩ f).card ≤ 1 at hl
  by_cases hz : (e ∩ f).card = 0
  · exact ⟨.disjoint, e, he, f, hf, hef, Finset.card_eq_zero.mp hz⟩
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp (show (e ∩ f).card = 1 by omega)
    by_cases ha : x ∈ c.A
    · exact ⟨.aCommon, e, he, f, hf, hef, x, ha, hx⟩
    · exact ⟨.wCommon, e, he, f, hf, hef, x, by simpa [Cut.W] using ha, hx⟩

def Pack.hasRows (P : Pack) (c : Cut) (xs : List ℕ) : Prop :=
  P.rowProfile c = (xs : Multiset ℕ)

def Pack.HK (P : Pack) (c : Cut) (r h k : ℕ) : Prop :=
  P.r c = r ∧ P.h c = h ∧ P.k c = k ∧ P.p c + P.q c = 13 - r - h

theorem Pack.pure_sum (P : Pack) (c : Cut) (r h : ℕ)
    (hr : P.r c = r) (hh : P.h c = h) : P.p c + P.q c = 13 - r - h := by
  have ht := P.tally c
  change P.r c = r at hr
  change P.h c = h at hh
  omega

theorem Pack.r2_h_le_eleven (P : Pack) (c : Cut) (hr : P.r c = 2) : P.h c ≤ 11 := by
  have ht := P.tally c
  omega

/-- Geometry of a given cut from a v3 signed band. Palette and catalog
    guards are internal proof dependencies, not additional premises. -/
def R2Band.Applies (b : R2Band) (P : Pack) (c : Cut) : Prop :=
  let d := b.parameters
  P.r c = 2 ∧ P.h c = d.h ∧ P.k c = d.k ∧ P.p c + P.q c = d.pureSum ∧
  (P.p c, P.q c) ∈ d.allocations ∧
  (c.A.filter (fun a => P.row c a = 0)).card = d.emptyRows ∧
  (∃ xs ∈ d.rowProfiles, P.hasRows c xs) ∧
  (∃ s : IntersectionType, P.PairType c s)

def R2Band.Closure (b : R2Band) : Prop :=
  ∀ P c, b.Applies P c → EFLF3.Colourable15 P.complete

/-- Four lifts per A row: the corresponding W-pairs are disjoint. -/
theorem Pack.row_le_four (P : Pack) (c : Cut) (a : Point) (ha : a ∈ c.A) :
    P.row c a ≤ 4 := by
  let F := (P.byACard c 1).filter (a ∈ ·)
  let Wpart (e : Triple) := e ∩ c.W
  have hwpart (e : Triple) (he : e ∈ F) : (Wpart e).card = 2 := by
    have hef := Finset.mem_filter.mp he
    have he' := Finset.mem_filter.mp hef.1
    have ht := P.card_each ⟨e, he'.1⟩
    have hsum := c.card_inter_A_add_W e
    change e.card = 3 at ht
    dsimp [Wpart]
    have : (e ∩ c.A).card = 1 := he'.2
    omega
  have hdisj : (↑F : Set Triple).PairwiseDisjoint Wpart := by
    intro e he f hf hne
    change e ∈ F at he
    change f ∈ F at hf
    obtain ⟨he1, hea⟩ := Finset.mem_filter.mp he
    obtain ⟨hf1, hfa⟩ := Finset.mem_filter.mp hf
    have hlin := P.linear ⟨e, (Finset.mem_filter.mp he1).1⟩
      ⟨f, (Finset.mem_filter.mp hf1).1⟩ (by simpa using hne)
    change (e ∩ f).card ≤ 1 at hlin
    apply Finset.disjoint_left.mpr
    intro x hxe hxf
    have hxa : x ≠ a := by
      intro h; subst x
      have haw := (Finset.mem_inter.mp hxe).2
      simp [Cut.W, ha] at haw
    have hp : ({x,a} : Finset Point) ⊆ e ∩ f := by
      apply Finset.insert_subset_iff.mpr
      refine ⟨?_, Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨hea, hfa⟩)⟩
      exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxe).1, (Finset.mem_inter.mp hxf).1⟩
    have hle := Finset.card_le_card hp
    rw [Finset.card_pair hxa] at hle
    omega
  have hu : F.biUnion Wpart ⊆ c.W :=
    Finset.biUnion_subset_iff_forall_subset.mpr fun _ _ => Finset.inter_subset_right
  have hb := Finset.card_le_card hu
  rw [Finset.card_biUnion hdisj, Finset.sum_const_nat hwpart, c.card_W] at hb
  change F.card ≤ 4
  omega

/-- Sorted row multiplicities are a canonical seven-entry list. -/
def Pack.sortedRows (P : Pack) (c : Cut) : List ℕ := (P.rowProfile c).sort (· ≥ ·)

theorem Pack.sortedRows_coe (P : Pack) (c : Cut) :
    (P.sortedRows c : Multiset ℕ) = P.rowProfile c := Multiset.sort_eq _ _

theorem Pack.sortedRows_length (P : Pack) (c : Cut) : (P.sortedRows c).length = 7 := by
  rw [Pack.sortedRows, Multiset.length_sort, Pack.rowProfile, Multiset.card_map]
  exact c.card_A

theorem Pack.sortedRows_sum (P : Pack) (c : Cut) : (P.sortedRows c).sum = P.h c := by
  rw [← Multiset.sum_coe, P.sortedRows_coe, Pack.rowProfile, Finset.sum_map_val, P.sum_rows]

theorem Pack.sortedRows_zeros (P : Pack) (c : Cut) :
    (P.sortedRows c).count 0 = (c.A.filter fun a => P.row c a = 0).card := by
  rw [← Multiset.coe_count, P.sortedRows_coe, Pack.rowProfile, Multiset.count_map]
  simp only [Finset.card, Finset.filter_val, eq_comm]

theorem Pack.sortedRows_k (P : Pack) (c : Cut) :
    (P.sortedRows c).sum - (7 - (P.sortedRows c).count 0) = P.k c := by
  rw [P.sortedRows_sum, P.sortedRows_zeros, P.k_eq_h_sub_occupied]
  have hp := Finset.card_filter_add_card_filter_not (s := c.A) (fun a => 0 < P.row c a)
  simp only [Nat.not_lt, Nat.le_zero, c.card_A] at hp
  omega

/-- Independently enumerate nonincreasing row profiles with a pointwise cap. -/
def descendingProfiles : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | n+1, cap => (List.range (cap+1)).flatMap fun x =>
      (descendingProfiles n x).map (x :: ·)

theorem mem_descendingProfiles (xs : List ℕ) (cap : ℕ)
    (hord : xs.Pairwise (· ≥ ·)) (hbound : ∀ x ∈ xs, x ≤ cap) :
    xs ∈ descendingProfiles xs.length cap := by
  induction xs generalizing cap with
  | nil => simp [descendingProfiles]
  | cons a xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hord
    exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by have := hbound a (by simp); omega),
      List.mem_map.mpr ⟨xs, ih a htail hhead, rfl⟩⟩

theorem Pack.sortedRows_enum (P : Pack) (c : Cut) :
    P.sortedRows c ∈ descendingProfiles 7 4 := by
  rw [← P.sortedRows_length c]
  apply mem_descendingProfiles
  · exact Multiset.pairwise_sort _ _
  · intro x hx
    have hm := (Multiset.mem_sort _).mp hx
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hm
    exact P.row_le_four c a ha

/-- Arithmetic data checked against the kernel enumeration, independent of the
    external geometric corpus. Every split is recovered from the tally. -/
def bandMatches (b : R2Band) (xs : List ℕ) : Prop :=
  let d := b.parameters
  d.h = xs.sum ∧ d.k = xs.sum - (7 - xs.count 0) ∧
  d.pureSum = 11 - xs.sum ∧ d.emptyRows = xs.count 0 ∧
  d.allocations = (List.range (12 - xs.sum)).map (fun p => (p, 11 - xs.sum - p)) ∧
  xs ∈ d.rowProfiles

instance (b : R2Band) (xs : List ℕ) : Decidable (bandMatches b xs) := by
  unfold bandMatches
  infer_instance

def gapMatches (g : R2Gap) (xs : List ℕ) (s : IntersectionType) : Prop :=
  g.h = xs.sum ∧ g.k = xs.sum - (7 - xs.count 0) ∧ g.rows = xs ∧ g.shore = s

instance (g : R2Gap) (xs : List ℕ) (s : IntersectionType) : Decidable (gapMatches g xs s) := by
  unfold gapMatches
  infer_instance

def types : List IntersectionType := [.disjoint, .aCommon, .wCommon]

def profileClassified (xs : List ℕ) : Bool :=
  if xs.sum > 11 then true else
    R2Band.all.any (fun b => decide (bandMatches b xs)) ||
      types.all (fun s => R2Gap.all.any (fun g => decide (gapMatches g xs s)))

private theorem profiles_checked : (descendingProfiles 7 4).all profileClassified = true := by
  decide +kernel

theorem gap_bounds : R2Gap.all.all (fun g => decide (g.h ≤ 7 ∧ (g.h = 7 → 2 ≤ g.k))) = true := by
  decide +kernel

/-- Counts of the formal residual indices. Witness existence is checked
    separately from the supplied literal corpus, not asserted by this count. -/
theorem gap_counts : (R2Gap.all.filter R2Gap.witnessed).length = 55 ∧
    (R2Gap.all.filter (fun g => !g.witnessed)).length = 53 := by
  decide +kernel

/-- An uncovered r=2 obligation is for a given cut and exact cell, with every
    possible pure split. A recorded witness is not needed to apply a proof. -/
def R2Gap.Closure (g : R2Gap) : Prop :=
  ∀ (P : Pack) (c : Cut), P.HK c 2 g.h g.k → P.hasRows c g.rows → P.PairType c g.shore →
    EFLF3.Colourable15 P.complete

theorem Pack.r2_classify (P : Pack) (c : Cut) (hr : P.r c = 2) :
    (∃ b : R2Band, b.Applies P c) ∨
    ∃ g ∈ R2Gap.all, P.HK c 2 g.h g.k ∧ P.hasRows c g.rows ∧ P.PairType c g.shore := by
  let xs := P.sortedRows c
  have hsum : xs.sum = P.h c := P.sortedRows_sum c
  have hle : ¬ xs.sum > 11 := by rw [hsum]; exact Nat.not_lt.mpr (P.r2_h_le_eleven c hr)
  have hk : xs.sum - (7 - xs.count 0) = P.k c := P.sortedRows_k c
  have hrows : P.hasRows c xs := (P.sortedRows_coe c).symm
  have hp : P.p c + P.q c = 11 - xs.sum := by
    rw [hsum]; exact P.pure_sum c 2 (P.h c) hr rfl
  obtain ⟨s, hs⟩ := P.exists_pairType c hr
  have hv := List.all_eq_true.mp profiles_checked xs (P.sortedRows_enum c)
  simp only [profileClassified, ite_eq_right hle, Bool.or_eq_true] at hv
  rcases hv with hb | hg
  · obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hb
    obtain ⟨bh, bk, bp, bz, ba, br⟩ := of_decide_eq_true hb
    left
    refine ⟨b, hr, hsum.symm.trans bh.symm, hk.symm.trans bk.symm, hp.trans bp.symm,
      ?_, (P.sortedRows_zeros c).symm.trans bz.symm, ⟨xs, br, hrows⟩, ⟨s, hs⟩⟩
    rw [ba]
    apply List.mem_map.mpr
    exact ⟨P.p c, List.mem_range.mpr (by omega), by congr 1; omega⟩
  · have ht : s ∈ types := by cases s <;> simp [types]
    obtain ⟨g, hg, hm⟩ := List.any_eq_true.mp (List.all_eq_true.mp hg s ht)
    obtain ⟨gh, gk, gr, gs⟩ := of_decide_eq_true hm
    have hp' := P.pure_sum c 2 g.h hr (hsum.symm.trans gh.symm)
    right
    exact ⟨g, hg, ⟨hr, hsum.symm.trans gh.symm, hk.symm.trans gk.symm, hp'⟩,
      gr ▸ hrows, gs ▸ hs⟩

/-- The high-h part of the v3 registry is not a residual hypothesis. -/
theorem Pack.r2_high_registered (P : Pack) (c : Cut) (hr : P.r c = 2)
    (hh : 8 ≤ P.h c) : ∃ b : R2Band, b.Applies P c := by
  rcases P.r2_classify c hr with h | ⟨g, hg, hgcut, _⟩
  · exact h
  · have hl := (of_decide_eq_true (List.all_eq_true.mp gap_bounds g hg)).1
    have he := hgcut.2.1
    omega

/-- A full r=1 block applies to a given cut. Extra endpoint conditions in
    component proofs are not assumptions of the two full h=7 blocks. -/
def R1Band.Applies (b : R1Band) (P : Pack) (c : Cut) : Prop :=
  let d := b.parameters
  P.r c = 1 ∧ P.h c = d.h ∧ P.k c = d.k ∧ P.p c + P.q c = d.pureSum ∧
  (P.p c, P.q c) ∈ d.allocations ∧
  (c.A.filter (fun a => P.row c a = 0)).card = d.emptyRows ∧
  (∃ xs ∈ d.rowProfiles, P.hasRows c xs)

def R1Band.Closure (b : R1Band) : Prop :=
  ∀ (P : Pack) (c : Cut), b.Applies P c → EFLF3.Colourable15 P.complete

private def oneBandMatches (b : R1Band) (xs : List ℕ) : Prop :=
  let d := b.parameters
  d.h = xs.sum ∧ d.k = xs.sum - (7 - xs.count 0) ∧
  d.pureSum = 12 - xs.sum ∧ d.emptyRows = xs.count 0 ∧
  d.allocations = (List.range (13 - xs.sum)).map (fun p => (p, 12 - xs.sum - p)) ∧
  xs ∈ d.rowProfiles

private instance (b : R1Band) (xs : List ℕ) : Decidable (oneBandMatches b xs) := by
  unfold oneBandMatches
  infer_instance

private def checkH7One (xs : List ℕ) : Bool :=
  if xs.sum = 7 ∧ xs.sum - (7 - xs.count 0) ≤ 1 then
    R1Band.all.any (fun b => decide (oneBandMatches b xs)) else true

private theorem oneH7ProfilesChecked : (descendingProfiles 7 4).all checkH7One = true := by
  decide +kernel

/-- Both full r=1 h=7 bands are dispatched by the kernel, not residual.
    The endpoint case split used to prove colourability is internal to the
    local hypotheses, not a condition of this geometric classification. -/
theorem Pack.r1_h7_classify (P : Pack) (c : Cut) (hr : P.r c = 1)
    (hh : P.h c = 7) (hk₀ : P.k c ≤ 1) : ∃ b : R1Band, b.Applies P c := by
  let xs := P.sortedRows c
  have hsum : xs.sum = P.h c := P.sortedRows_sum c
  have hk : xs.sum - (7 - xs.count 0) = P.k c := P.sortedRows_k c
  have hrows : P.hasRows c xs := (P.sortedRows_coe c).symm
  have hp : P.p c + P.q c = 12 - xs.sum := by
    rw [hsum]
    exact P.pure_sum c 1 (P.h c) hr rfl
  have hv := List.all_eq_true.mp oneH7ProfilesChecked xs (P.sortedRows_enum c)
  have shape : xs.sum = 7 ∧ xs.sum - (7 - xs.count 0) ≤ 1 := by exact ⟨hsum.trans hh, hk ▸ hk₀⟩
  simp only [checkH7One, ite_eq_left shape] at hv
  obtain ⟨b, _, hb⟩ := List.any_eq_true.mp hv
  obtain ⟨bh, bk, bp, bz, ba, br⟩ := of_decide_eq_true hb
  refine ⟨b, hr, hsum.symm.trans bh.symm, hk.symm.trans bk.symm, hp.trans bp.symm,
    ?_, (P.sortedRows_zeros c).symm.trans bz.symm, ⟨xs, br, hrows⟩⟩
  rw [ba]
  apply List.mem_map.mpr
  exact ⟨P.p c, List.mem_range.mpr (by omega), by congr 1; omega⟩

/-- Independent r=0/1 review candidates, not part of the r=2 inventory. -/
inductive LocalKey where
  | r0k_le_one
  | r0k2 (h : ℕ)
  | r0k3 (h : ℕ)
  | r0h8_3221000
  | r0h10_2222110 | r0h10_3221110
  | r0h11_2222111 | r0h11_3221111
  | r1lowCapped
  | r1h8_2221100 | r1h9_2221110
  | r1h10_2221111 (p : ℕ)
  | r1h10_3211111_capped | r1h10_4111111_capped
  | r1h10_3211111_uncapped (p : ℕ)
  deriving DecidableEq, Repr

/-- Predicates are on the *given* cut. A proof that some other cut exists,
    or that a template can be coloured, does not alone inhabit a local closure. -/
def LocalKey.Applies (key : LocalKey) (P : Pack) (c : Cut) : Prop :=
  let rows := P.hasRows c
  let band := P.HK c
  match key with
  | .r0k_le_one => P.r c = 0 ∧ P.k c ≤ 1
  | .r0k2 h => 6 ≤ h ∧ h ≤ 9 ∧ band 0 h 2 ∧
      ∀ a ∈ c.A, P.row c a = 3 → 1 ≤ P.pureARow c a
  | .r0k3 h => 7 ≤ h ∧ h ≤ 10 ∧ band 0 h 3 ∧ P.capped c
  | .r0h8_3221000 => band 0 8 4 ∧ rows [3,2,2,1,0,0,0] ∧ P.capped c
  | .r0h10_2222110 => band 0 10 4 ∧ rows [2,2,2,2,1,1,0] ∧ P.capped c
  | .r0h10_3221110 => band 0 10 4 ∧ rows [3,2,2,1,1,1,0] ∧ P.capped c
  | .r0h11_2222111 => band 0 11 4 ∧ rows [2,2,2,2,1,1,1] ∧ P.capped c
  | .r0h11_3221111 => band 0 11 4 ∧ rows [3,2,2,1,1,1,1] ∧ P.capped c
  | .r1lowCapped => P.r c = 1 ∧ P.h c ≤ 5 ∧ P.capped c
  | .r1h8_2221100 => band 1 8 3 ∧ rows [2,2,2,1,1,0,0] ∧
      P.p c = 3 ∧ P.q c = 1 ∧ P.touched c = 1
  | .r1h9_2221110 => band 1 9 3 ∧ rows [2,2,2,1,1,1,0] ∧
      P.p c = 2 ∧ P.q c = 1 ∧ P.touched c = 2
  | .r1h10_2221111 p => p ≤ 2 ∧ band 1 10 3 ∧ rows [2,2,2,1,1,1,1] ∧
      P.p c = p ∧ P.q c = 2 - p
  | .r1h10_3211111_capped => band 1 10 3 ∧ rows [3,2,1,1,1,1,1] ∧ P.capped c
  | .r1h10_4111111_capped => band 1 10 3 ∧ rows [4,1,1,1,1,1,1] ∧ P.capped c
  | .r1h10_3211111_uncapped p => p ≤ 2 ∧ band 1 10 3 ∧ rows [3,2,1,1,1,1,1] ∧
      P.p c = p ∧ P.q c = 2 - p ∧
      ∃ a ∈ c.A, P.row c a = 3 ∧ P.pureARow c a = 0

/-- Local proofs are supplied as arguments. No external replay is an axiom. -/
def LocalKey.Closure (key : LocalKey) : Prop :=
  ∀ P c, key.Applies P c → EFLF3.Colourable15 P.complete

def Pack.Registered (P : Pack) (c : Cut) : Prop :=
  (∃ b : R2Band, b.Applies P c) ∨
  (∃ b : R1Band, b.Applies P c) ∨ (∃ key : LocalKey, key.Applies P c)

theorem Pack.r1_h7_registered (P : Pack) (c : Cut) (hr : P.r c = 1)
    (hh : P.h c = 7) (hk : P.k c ≤ 1) : P.Registered c :=
  Or.inr (Or.inl (P.r1_h7_classify c hr hh hk))

/-- A residual world identifies the exact count of exceptions and, for two,
    their intersection type. -/
inductive World where
  | r0 | r1 | r2 (s : IntersectionType)
  deriving DecidableEq, Repr

def World.Holds (world : World) (P : Pack) (c : Cut) : Prop :=
  match world with
  | .r0 => P.r c = 0
  | .r1 => P.r c = 1
  | .r2 s => P.r c = 2 ∧ P.PairType c s

structure CutSignature where
  h : ℕ
  k : ℕ
  p : ℕ
  q : ℕ
  rows : Multiset ℕ
  deriving DecidableEq

def Pack.signature (P : Pack) (c : Cut) : CutSignature :=
  ⟨P.h c, P.k c, P.p c, P.q c, P.rowProfile c⟩

/-- Index unregistered r=0/1 obligations by exact counts and row profile.
    The r=2 branch instead uses only the 108 enumerated `R2Gap` cells. -/
def ResidualClosure (world : World) (sig : CutSignature) : Prop :=
  ∀ P c, world.Holds P c → P.r c ≤ 1 → P.signature c = sig → ¬ P.Registered c →
    EFLF3.Colourable15 P.complete

structure RegisteredClosures : Prop where
  r2 : ∀ band, R2Band.Closure band
  r1 : ∀ band, R1Band.Closure band
  r01 : ∀ key, LocalKey.Closure key

structure LocalClosures : Prop extends RegisteredClosures where
  residualR01 : ∀ world sig, ResidualClosure world sig
  residualR2Witnessed : ∀ g ∈ R2Gap.all, g.witnessed = true → R2Gap.Closure g
  residualR2Arithmetic : ∀ g ∈ R2Gap.all, g.witnessed = false → R2Gap.Closure g

theorem Pack.registered_is_weak (P : Pack) (c : Cut) (hc : P.Registered c) :
    P.r c ≤ 2 := by
  rcases hc with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨key, hk⟩
  · exact (show P.r c = 2 from hb.1).le
  · have hr : P.r c = 1 := hb.1
    omega
  · cases key <;> simp only [LocalKey.Applies, Pack.HK] at hk <;> omega

theorem Pack.colour_of_registered (P : Pack) (c : Cut)
    (localClosures : RegisteredClosures) (hc : P.Registered c) :
    EFLF3.Colourable15 P.complete := by
  rcases hc with ⟨band, hb⟩ | ⟨band, hb⟩ | ⟨key, hk⟩
  · exact localClosures.r2 band P c hb
  · exact localClosures.r1 band P c hb
  · exact localClosures.r01 key P c hk

theorem Pack.world_of_weak (P : Pack) (c : Cut) (hc : P.r c ≤ 2) :
    ∃ world : World, world.Holds P c := by
  have cases : P.r c = 0 ∨ P.r c = 1 ∨ P.r c = 2 := by omega
  rcases cases with hr | hr | hr
  · exact ⟨.r0, hr⟩
  · exact ⟨.r1, hr⟩
  · obtain ⟨s, hs⟩ := P.exists_pairType c hr
    exact ⟨.r2 s, hr, hs⟩

theorem Pack.colour_of_weak_cut (P : Pack) (c : Cut) (hc : P.r c ≤ 2)
    (localClosures : LocalClosures) : EFLF3.Colourable15 P.complete := by
  by_cases hr : P.Registered c
  · exact P.colour_of_registered c localClosures.toRegisteredClosures hr
  · by_cases htwo : P.r c = 2
    · rcases P.r2_classify c htwo with hb | ⟨g, hg, hh, hrows, hshore⟩
      · exact False.elim (hr (Or.inl hb))
      · cases hw : g.witnessed
        · exact localClosures.residualR2Arithmetic g hg hw P c hh hrows hshore
        · exact localClosures.residualR2Witnessed g hg hw P c hh hrows hshore
    · obtain ⟨world, hw⟩ := P.world_of_weak c hc
      exact localClosures.residualR01 world (P.signature c) P c hw (by omega) rfl hr

/-- End-to-end conditional theorem for the pure 79-line pack problem.
    The weak cut is unconditional. Colourability still has exactly the given
    local proof dependencies. This is not a theorem on arbitrary linear spaces. -/
theorem Pack.exists_weak_cut_and_colour (P : Pack) (localClosures : LocalClosures) :
    ∃ c : Cut, P.r c ≤ 2 ∧ EFLF3.Colourable15 P.complete := by
  obtain ⟨c, hc⟩ := P.exists_cut_aawCount_le_two
  exact ⟨c, hc, P.colour_of_weak_cut c hc localClosures⟩

end EFLF3.WeakCut
