module

public import EFLF3.WeakCut.Pencil

public section

namespace EFLF3.WeakCut

open Finset BigOperators

/-- Count the k-subsets of V that take exactly t elements from B. The factors
    choose the part inside B and the part outside B independently. -/
lemma card_powersetCard_inter_eq {α : Type*} [DecidableEq α]
    (V B : Finset α) (hb : B ⊆ V) (k t : ℕ) :
    ((V.powersetCard k).filter (fun s => (s ∩ B).card = t)).card =
      if t ≤ k then B.card.choose t * (V.card - B.card).choose (k - t) else 0 := by
  split
  next htk =>
    rw [← card_sdiff_of_subset hb, ← card_powersetCard, ← card_powersetCard, ← card_product]
    refine card_bij' (fun s _ => (s ∩ B, s \ B)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
    · intro s h
      obtain ⟨hs, ht⟩ := mem_filter.mp h
      obtain ⟨hsub, hk⟩ := mem_powersetCard.mp hs
      have hh := card_inter_add_card_sdiff s B
      exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, ht⟩,
        mem_powersetCard.mpr ⟨fun x hx => mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hx).1,
          (mem_sdiff.mp hx).2⟩, by change (s \ B).card = k - t; omega⟩⟩
    · intro p h
      obtain ⟨h1, h2⟩ := mem_product.mp h
      obtain ⟨hs1, hc1⟩ := mem_powersetCard.mp h1
      obtain ⟨hs2, hc2⟩ := mem_powersetCard.mp h2
      have hd : Disjoint p.1 p.2 := disjoint_left.mpr (fun _ hx hy => (mem_sdiff.mp (hs2 hy)).2 (hs1 hx))
      have hEq : (p.1 ∪ p.2) ∩ B = p.1 := by
        ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hp | hp, hx⟩
          · exact hp
          · exact ((mem_sdiff.mp (hs2 hp)).2 hx).elim
        · exact fun hx => ⟨Or.inl hx, hs1 hx⟩
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (hs1.trans hb)
        (hs2.trans sdiff_subset), by rw [card_union_of_disjoint hd, hc1, hc2]; omega⟩,
        by rw [hEq, hc1]⟩
    · intro s _
      ext x
      by_cases h : x ∈ B <;> simp_all
    · intro p h
      obtain ⟨h1, h2⟩ := mem_product.mp h
      have hs1 := (mem_powersetCard.mp h1).1
      have hs2 := (mem_powersetCard.mp h2).1
      apply Prod.ext
      · ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hp | hp, hx⟩
          · exact hp
          · exact ((mem_sdiff.mp (hs2 hp)).2 hx).elim
        · exact fun hx => ⟨Or.inl hx, hs1 hx⟩
      · ext x
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hp | hp, hx⟩
          · exact (hx (hs1 hp)).elim
          · exact hp
        · exact fun hx => ⟨Or.inr hx, (mem_sdiff.mp (hs2 hx)).2⟩
  next htk =>
    apply card_eq_zero.mpr
    apply filter_eq_empty_iff.mpr
    intro s hs hi
    have hh := (mem_powersetCard.mp hs).2
    have ht : (s ∩ B).card ≤ s.card := card_le_card inter_subset_left
    omega

@[expose] def binHit (n j k t : ℕ) : ℕ :=
  if t ≤ k then j.choose t * (n - j).choose (k - t) else 0

/-- A two-point hit split across the two independent choices of a full-petal
    orbit. `k` counts successful selected petals and `2-k` selected free points. -/
@[expose] def fullOrbitHits (d n f u j : ℕ) : ℕ :=
  ∑ k ∈ range 3, binHit d j f k * binHit n (3 - j) u (2 - k)

lemma card_two_block_hit {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V B : Finset α) (U C : Finset β) (hBV : B ⊆ V) (hCU : C ⊆ U) (f u : ℕ) :
    (((V.powersetCard f) ×ˢ (U.powersetCard u)).filter
      (fun p => (p.1 ∩ B).card + (p.2 ∩ C).card = 2)).card =
      ∑ k ∈ range 3, binHit V.card B.card f k * binHit U.card C.card u (2-k) := by
  let R := (V.powersetCard f) ×ˢ (U.powersetCard u)
  let S := R.filter (fun p => (p.1 ∩ B).card + (p.2 ∩ C).card = 2)
  let v (p : Finset α × Finset β) := (p.1 ∩ B).card
  have hh : S.filter (fun p => v p ∈ range 3) = S := by
    apply filter_eq_self.mpr
    intro p hp
    have he := (mem_filter.mp hp).2
    exact mem_range.mpr (show v p < 3 from by dsimp [v]; omega)
  have hs := sum_card_fiberwise_eq_card_filter S (range 3) v
  rw [hh] at hs
  change S.card = _
  rw [← hs]
  apply sum_congr rfl
  intro k hk
  have hk' := mem_range.mp hk
  have hEq : (S.filter (fun p => v p = k)) =
      ((V.powersetCard f).filter (fun s => (s ∩ B).card = k)) ×ˢ
      ((U.powersetCard u).filter (fun s => (s ∩ C).card = 2-k)) := by
    ext p
    rw [mem_product]
    simp only [S, R, v, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨h1,h2⟩,ha⟩,hv⟩
      exact ⟨⟨h1,hv⟩,⟨h2,by omega⟩⟩
    · rintro ⟨⟨h1,hv⟩,⟨h2,hw⟩⟩
      exact ⟨⟨⟨h1,h2⟩,by omega⟩,hv⟩
  rw [hEq, card_product, card_powersetCard_inter_eq V B hBV, card_powersetCard_inter_eq U C hCU]
  rfl

/-- A full-petal cut chooses entire petals, some free supported points and a
    fixed selection of isolates, together with the pencil centre. -/
@[expose] def fullSide (o : Point) (G : Finset Triple) (L I : Finset Point) : Finset Point :=
  insert o (G.biUnion id ∪ (L ∪ I))

@[expose] def Pack.hitPetals (P : Pack) (o : Point) (e : Triple) : Finset Triple :=
  (P.petals o).filter (fun p => (e ∩ p).Nonempty)

lemma Pack.petal_points_subset_neighbors (P : Pack) {o : Point} {G : Finset Triple}
    (hG : G ⊆ P.petals o) : G.biUnion id ⊆ P.neighbors o := by
  rw [← P.petals_union o]
  exact fun _ hx => by
    obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨p, hG hp, hxp⟩

lemma Pack.card_selected_petal_points (P : Pack) {o : Point} {G : Finset Triple}
    (hG : G ⊆ P.petals o) : (G.biUnion id).card = 2 * G.card := by
  have hdis : (↑G : Set Triple).PairwiseDisjoint id := by
    intro p hp q hq hn
    exact P.petal_disjoint o (hG hp) (hG hq) hn
  rw [card_biUnion hdis]
  calc
    _ = ∑ _p ∈ G, (2 : ℕ) := sum_congr rfl (fun _ hp => P.card_petal (hG hp))
    _ = _ := by simp [Nat.mul_comm]

lemma Pack.fullSide_card (P : Pack) {o : Point} (ho : o ∈ P.support)
    {G : Finset Triple} {L I : Finset Point} (hG : G ⊆ P.petals o)
    (hL : L ⊆ P.pencilFree o) (hI : I ⊆ P.isolated) :
    (fullSide o G L I).card = 1 + 2 * G.card + L.card + I.card := by
  let N := G.biUnion id
  have hN := P.petal_points_subset_neighbors hG
  change N ⊆ P.neighbors o at hN
  have hNs := hN.trans (P.neighbors_subset_support_erase o)
  have hNL : Disjoint N L := disjoint_left.mpr (fun _ hx hl => (mem_sdiff.mp (hL hl)).2 (hN hx))
  have hNI : Disjoint N I := disjoint_left.mpr (fun _ hx hi =>
    disjoint_left.mp P.isolated_disjoint_support (hI hi) (mem_erase.mp (hNs hx)).2)
  have hLI : Disjoint L I := disjoint_left.mpr (fun _ hl hi =>
    disjoint_left.mp P.isolated_disjoint_support (hI hi) (mem_erase.mp (mem_sdiff.mp (hL hl)).1).2)
  have hon : o ∉ N := fun h => (mem_erase.mp (hNs h)).1 rfl
  have hol : o ∉ L := fun h => (mem_erase.mp (mem_sdiff.mp (hL h)).1).1 rfl
  have hoi : o ∉ I := fun h => disjoint_left.mp P.isolated_disjoint_support (hI h) ho
  have hnot : o ∉ N ∪ (L ∪ I) := by simp [hon, hol, hoi]
  have hdis : Disjoint N (L ∪ I) := by simpa using And.intro hNL hNI
  change (insert o (N ∪ (L ∪ I))).card = _
  rw [card_insert_of_notMem hnot, card_union_of_disjoint hdis, card_union_of_disjoint hLI]
  have hNc : N.card = 2 * G.card := P.card_selected_petal_points hG
  omega

lemma Pack.card_offcenter_selected_hits (P : Pack) {o : Point} {e : Triple}
    (he : e ∈ P.nonPencil o) {G : Finset Triple} (hG : G ⊆ P.petals o) :
    (e ∩ G.biUnion id).card = (G ∩ P.hitPetals o e).card := by
  have hEq : e ∩ G.biUnion id = G.biUnion (fun p => e ∩ p) := by
    ext x
    simp only [mem_inter, mem_biUnion, id_eq]
    constructor
    · rintro ⟨hx, p, hp, hxp⟩
      exact ⟨p, hp, hx, hxp⟩
    · rintro ⟨p, hp, hx, hxp⟩
      exact ⟨hx, p, hp, hxp⟩
  have hdis : (↑G : Set Triple).PairwiseDisjoint (fun p => e ∩ p) := by
    intro p hp q hq hn
    exact (P.petal_disjoint o (hG hp) (hG hq) hn).mono inter_subset_right inter_subset_right
  rw [hEq, card_biUnion hdis]
  have hEq' : G ∩ P.hitPetals o e = G.filter (fun p => (e ∩ p).Nonempty) := by
    ext p
    rw [mem_inter, mem_filter]
    simp only [Pack.hitPetals, mem_filter]
    exact ⟨fun ⟨hp, _, hne⟩ => ⟨hp,hne⟩, fun ⟨hp,hne⟩ => ⟨hp,hG hp,hne⟩⟩
  rw [hEq', card_eq_sum_ones, sum_filter]
  apply sum_congr rfl
  intro p hp
  obtain ⟨he', ho⟩ := P.mem_nonPencil.mp he
  have hh := P.offcenter_meets_petal_at_most_one he' ho (hG hp)
  by_cases hn : (e ∩ p).Nonempty
  · have hpos := card_pos.mpr hn
    rw [ite_eq_left hn]
    omega
  · rw [ite_eq_right hn]
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hn)

lemma Pack.card_hitPetals (P : Pack) {o : Point} {e : Triple} (he : e ∈ P.nonPencil o) :
    (P.hitPetals o e).card = P.tipCount o e := by
  have hh := P.card_offcenter_selected_hits he (subset_refl (P.petals o))
  have hp : P.hitPetals o e ⊆ P.petals o := filter_subset ..
  rw [P.petals_union, inter_eq_right.mpr hp] at hh
  exact hh.symm

lemma Pack.fullSide_offcenter_hits (P : Pack) {o : Point} {e : Triple}
    (he : e ∈ P.nonPencil o) {G : Finset Triple} {L I : Finset Point} (hG : G ⊆ P.petals o)
    (hL : L ⊆ P.pencilFree o) (hI : I ⊆ P.isolated) :
    (e ∩ fullSide o G L I).card = (G ∩ P.hitPetals o e).card + (L ∩ (e ∩ P.pencilFree o)).card := by
  obtain ⟨he', heo⟩ := P.mem_nonPencil.mp he
  have hN := P.petal_points_subset_neighbors hG
  have hEq : e ∩ fullSide o G L I = (e ∩ G.biUnion id) ∪ (L ∩ (e ∩ P.pencilFree o)) := by
    ext x
    simp only [fullSide, mem_inter, mem_insert, mem_union]
    constructor
    · rintro ⟨hxe, heq | hn | hl | hi⟩
      · exact (heo (heq ▸ hxe)).elim
      · exact Or.inl ⟨hxe,hn⟩
      · exact Or.inr ⟨hl,hxe,hL hl⟩
      · exact (disjoint_left.mp P.isolated_disjoint_support (hI hi) (P.triple_subset_support he' hxe)).elim
    · rintro (⟨he,hg⟩ | ⟨hl,he,_⟩)
      · exact ⟨he,Or.inr (Or.inl hg)⟩
      · exact ⟨he,Or.inr (Or.inr (Or.inl hl))⟩
  have hdis : Disjoint (e ∩ G.biUnion id) (L ∩ (e ∩ P.pencilFree o)) :=
    disjoint_left.mpr (fun _ hx hy =>
      (mem_sdiff.mp (hL (mem_inter.mp hy).1)).2 (hN (mem_inter.mp hx).2))
  rw [hEq, card_union_of_disjoint hdis, P.card_offcenter_selected_hits he hG]

lemma Pack.fullSide_star_no_aaw (P : Pack) {o : Point} {e : Triple}
    (he : e ∈ P.star o) {G : Finset Triple} {L I : Finset Point} (hG : G ⊆ P.petals o)
    (hL : L ⊆ P.pencilFree o) (hI : I ⊆ P.isolated) :
    (e ∩ fullSide o G L I).card ≠ 2 := by
  obtain ⟨he', hoe⟩ := mem_filter.mp he
  let p := e.erase o
  have hp : p ∈ P.petals o := mem_image.mpr ⟨e, he, rfl⟩
  by_cases hpG : p ∈ G
  · have hsub : e ⊆ fullSide o G L I := by
      intro x hx
      by_cases hn : x = o
      · exact mem_insert.mpr (Or.inl hn)
      · exact mem_insert.mpr (Or.inr (mem_union.mpr (Or.inl
          (mem_biUnion.mpr ⟨p,hpG,mem_erase.mpr ⟨hn,hx⟩⟩))))
    rw [inter_eq_left.mpr hsub, P.triple_card he']
    decide
  · have hEq : e ∩ fullSide o G L I = {o} := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxe,hxA⟩ := mem_inter.mp hx
        apply mem_singleton.mpr
        by_contra hne
        have hxp : x ∈ p := mem_erase.mpr ⟨hne,hxe⟩
        have hxn : x ∈ P.neighbors o := P.mem_neighbors_iff.mpr ⟨hne,e,he',hoe,hxe⟩
        have hx' := (mem_insert.mp hxA).resolve_left hne
        rcases mem_union.mp hx' with hN | hLI
        · obtain ⟨q,hq,hxq⟩ := mem_biUnion.mp hN
          have hneq : p ≠ q := fun h => hpG (h ▸ hq)
          exact disjoint_left.mp (P.petal_disjoint o hp (hG hq) hneq) hxp hxq
        · rcases mem_union.mp hLI with hl | hi
          · exact (mem_sdiff.mp (hL hl)).2 hxn
          · exact disjoint_left.mp P.isolated_disjoint_support (hI hi) (P.triple_subset_support he' hxe)
      · intro hx
        have hh := mem_singleton.mp hx
        subst x
        exact mem_inter.mpr ⟨hoe, mem_insert_self ..⟩
    rw [hEq, card_singleton]
    decide

lemma Pack.fullOrbit_count_for_triple (P : Pack) {o : Point} {e : Triple}
    (he : e ∈ P.nonPencil o) {I : Finset Point} (hI : I ⊆ P.isolated) (f u : ℕ) :
    ((((P.petals o).powersetCard f) ×ˢ ((P.pencilFree o).powersetCard u)).filter
      (fun p => (e ∩ fullSide o p.1 p.2 I).card = 2)).card =
    fullOrbitHits (P.degree o) (P.pencilFree o).card f u (P.tipCount o e) := by
  let R := ((P.petals o).powersetCard f) ×ˢ ((P.pencilFree o).powersetCard u)
  have hEq : R.filter (fun p => (e ∩ fullSide o p.1 p.2 I).card = 2) =
      R.filter (fun p => (p.1 ∩ P.hitPetals o e).card + (p.2 ∩ (e ∩ P.pencilFree o)).card = 2) := by
    ext p
    rw [mem_filter,mem_filter]
    constructor <;> rintro ⟨hp,hh⟩ <;> refine ⟨hp,?_⟩ <;>
      obtain ⟨hG,hL⟩ := mem_product.mp hp <;>
      (rw [P.fullSide_offcenter_hits he (mem_powersetCard.mp hG).1 (mem_powersetCard.mp hL).1 hI] at * ; assumption)
  change (R.filter _).card = _
  have hb : P.hitPetals o e ⊆ P.petals o := filter_subset ..
  have hc := card_two_block_hit (P.petals o) (P.hitPetals o e) (P.pencilFree o)
    (e ∩ P.pencilFree o) hb inter_subset_right f u
  change (R.filter _).card = _ at hc
  rw [hEq, hc, P.card_petals, P.card_hitPetals he]
  have hh := P.offcenter_split he
  have ht : (e ∩ P.pencilFree o).card = 3 - P.tipCount o e := by omega
  rw [ht]
  rfl

@[expose] def profileWeighted (P : Pack) (o : Point) (f u : ℕ) : ℕ :=
  ∑ j ∈ range 4, P.profile o j * fullOrbitHits (P.degree o) (P.pencilFree o).card f u j

lemma Pack.fullOrbit_total (P : Pack) (o : Point) {I : Finset Point}
    (hI : I ⊆ P.isolated) (f u : ℕ) :
    (∑ p ∈ ((P.petals o).powersetCard f) ×ˢ ((P.pencilFree o).powersetCard u),
      (P.triples.filter (fun e => (e ∩ fullSide o p.1 p.2 I).card = 2)).card) =
    profileWeighted P o f u := by
  let R := ((P.petals o).powersetCard f) ×ˢ ((P.pencilFree o).powersetCard u)
  let w := fullOrbitHits (P.degree o) (P.pencilFree o).card f u
  have ha (p : Finset Triple × Finset Point) :
      (P.triples.filter (fun e => (e ∩ fullSide o p.1 p.2 I).card = 2)).card =
      ∑ e ∈ P.triples, if (e ∩ fullSide o p.1 p.2 I).card = 2 then 1 else 0 := by
    rw [card_eq_sum_ones, sum_filter]
  have hb (e : Triple) :
      (∑ p ∈ R, if (e ∩ fullSide o p.1 p.2 I).card = 2 then (1 : ℕ) else 0) =
      (R.filter (fun p => (e ∩ fullSide o p.1 p.2 I).card = 2)).card := by
    rw [card_eq_sum_ones, sum_filter]
  calc
    _ = ∑ e ∈ P.triples, (R.filter (fun p => (e ∩ fullSide o p.1 p.2 I).card = 2)).card := by
      simp_rw [ha]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      exact hb e
    _ = ∑ e ∈ P.nonPencil o, w (P.tipCount o e) := by
      have hsplit (e : Triple) (he : e ∈ P.triples) :
          (R.filter (fun p => (e ∩ fullSide o p.1 p.2 I).card = 2)).card =
            if o ∉ e then w (P.tipCount o e) else 0 := by
        by_cases ho : o ∈ e
        · rw [ite_eq_right (not_not_intro ho)]
          apply card_eq_zero.mpr
          apply filter_eq_empty_iff.mpr
          intro p hp
          obtain ⟨hG,hL⟩ := mem_product.mp hp
          exact P.fullSide_star_no_aaw (mem_filter.mpr ⟨he,ho⟩)
            (mem_powersetCard.mp hG).1 (mem_powersetCard.mp hL).1 hI
        · rw [ite_eq_left ho]
          exact P.fullOrbit_count_for_triple (P.mem_nonPencil.mpr ⟨he,ho⟩) hI f u
      rw [sum_congr rfl hsplit, ← sum_filter]
      congr 1
      ext e
      exact mem_filter.trans P.mem_nonPencil.symm
    _ = _ := by
      have h := sum_fiberwise_of_maps_to (t := range 4) (g := P.tipCount o)
        (s := P.nonPencil o) (fun e he => mem_range.mpr (Nat.lt_succ_of_le (P.tipCount_le_three he)))
        (fun e => w (P.tipCount o e))
      rw [← h]
      apply sum_congr rfl
      intro j _
      have hc : (∑ e ∈ (P.nonPencil o).filter (fun e => P.tipCount o e = j), w (P.tipCount o e)) =
          ∑ _e ∈ (P.nonPencil o).filter (fun e => P.tipCount o e = j), w j :=
        sum_congr rfl (fun e he => congrArg w (mem_filter.mp he).2)
      rw [hc, sum_const]
      rfl

/-- A strict full-petal orbit mean below `k+1` gives a cut with at most `k` AAWs. -/
theorem Pack.cut_of_fullOrbit_lt_succ (P : Pack) {o : Point} (ho : o ∈ P.support)
    (k f u i : ℕ) (hi : i ≤ P.z) (hseven : 1 + 2*f + u + i = 7)
    (havg : profileWeighted P o f u < (k + 1) * ((P.degree o).choose f * (P.pencilFree o).card.choose u)) :
    ∃ c : Cut, P.aawCount c ≤ k := by
  obtain ⟨I, hI, hIc⟩ := exists_subset_card_eq (show i ≤ P.isolated.card from hi)
  let R := ((P.petals o).powersetCard f) ×ˢ ((P.pencilFree o).powersetCard u)
  have hRc : R.card = (P.degree o).choose f * (P.pencilFree o).card.choose u := by
    simp [R, card_product, card_powersetCard, P.card_petals]
  by_contra! hn
  have hh : (k + 1) * R.card ≤ ∑ p ∈ R,
      (P.triples.filter (fun e => (e ∩ fullSide o p.1 p.2 I).card = 2)).card := by
    calc
      _ = ∑ _p ∈ R, (k + 1) := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hG,hL⟩ := mem_product.mp hp
        obtain ⟨hGs,hGc⟩ := mem_powersetCard.mp hG
        obtain ⟨hLs,hLc⟩ := mem_powersetCard.mp hL
        let c : Cut := ⟨fullSide o p.1 p.2 I, by
          rw [P.fullSide_card ho hGs hLs hI, hGc, hLc, hIc, hseven]⟩
        have hsub : P.aaw c ⊆ P.triples.filter (fun e => (e ∩ fullSide o p.1 p.2 I).card = 2) := by
          intro e he
          obtain ⟨he', h⟩ := mem_filter.mp he
          exact mem_filter.mpr ⟨he',h.1⟩
        exact (Nat.succ_le_of_lt (hn c)).trans (card_le_card hsub)
  change (k + 1) * R.card ≤ _ at hh
  rw [P.fullOrbit_total o hI f u, hRc] at hh
  omega

/-- A strict full-petal orbit mean below three gives a weak cut. -/
theorem Pack.weak_cut_of_fullOrbit (P : Pack) {o : Point} (ho : o ∈ P.support)
    (f u i : ℕ) (hi : i ≤ P.z) (hseven : 1 + 2*f + u + i = 7)
    (havg : profileWeighted P o f u < 3 * ((P.degree o).choose f * (P.pencilFree o).card.choose u)) :
    ∃ c : Cut, P.aawCount c ≤ 2 :=
  P.cut_of_fullOrbit_lt_succ ho 2 f u i hi hseven havg

end EFLF3.WeakCut
