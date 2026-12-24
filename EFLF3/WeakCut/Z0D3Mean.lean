module

public import EFLF3.WeakCut.OrbitCounts

@[expose] public section

namespace EFLF3.WeakCut

open Finset BigOperators

def Pack.baseHits (P : Pack) (S : Finset Point) (j : ℕ) : Finset Triple :=
  P.triples.filter fun e => (e ∩ S).card = j

private lemma Pack.hits_le_three (P : Pack) {S : Finset Point} {e : Triple}
    (he : e ∈ P.triples) : (e ∩ S).card ≤ 3 :=
  (card_le_card inter_subset_left).trans_eq (P.triple_card he)

lemma Pack.baseHits_weight (P : Pack) (S : Finset Point) (w : ℕ → ℕ) :
    (∑ e ∈ P.triples, w (e ∩ S).card) =
      ∑ j ∈ range 4, (P.baseHits S j).card * w j := by
  have h := sum_fiberwise_of_maps_to (s := P.triples) (t := range 4)
    (g := fun e : Triple => (e ∩ S).card)
    (fun e he => mem_range.mpr (Nat.lt_succ_of_le (P.hits_le_three he))) (fun e => w (e ∩ S).card)
  rw [← h]
  apply sum_congr rfl
  intro j _
  rw [sum_congr rfl (g := fun _ => w j) (fun e he => by
    rw [(mem_filter.mp he).2])]
  simp [Pack.baseHits]

lemma Pack.baseHits_total (P : Pack) (S : Finset Point) :
    (P.baseHits S 0).card + (P.baseHits S 1).card + (P.baseHits S 2).card +
      (P.baseHits S 3).card = 13 := by
  have h := P.baseHits_weight S (fun _ => 1)
  have hs : ∑ _e ∈ P.triples, (1 : ℕ) = 13 := by simp [P.card_triples]
  rw [hs] at h
  simpa only [sum_range_succ, sum_range_zero, zero_add, mul_one] using h.symm

private def extHits (n k j : ℕ) : ℕ :=
  if j ≤ 2 then binHit n (3-j) k (2-j) else 0

private lemma added_points_hits (S R e : Finset Point) (hR : R ⊆ univ \ S) :
    (e ∩ (S ∪ R)).card = (e ∩ S).card + (R ∩ (e \ S)).card := by
  have heq : e ∩ (S ∪ R) = (e ∩ S) ∪ (R ∩ (e \ S)) := by
    ext x
    have hx (h : x ∈ R) : x ∉ S := (mem_sdiff.mp (hR h)).2
    simp only [mem_inter, mem_union, mem_sdiff]
    tauto
  rw [heq, card_union_of_disjoint]
  exact disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (mem_inter.mp hy).2).2 (mem_inter.mp hx).2

private lemma Pack.extHits_count (P : Pack) (S : Finset Point) (k : ℕ)
    {e : Triple} (he : e ∈ P.triples) :
    (((univ \ S).powersetCard k).filter (fun R => (e ∩ (S ∪ R)).card = 2)).card =
      extHits (15-S.card) k (e ∩ S).card := by
  let V := univ \ S
  let j := (e ∩ S).card
  have hV : V.card = 15-S.card := by rw [card_sdiff_of_subset (subset_univ S)]; rfl
  have hC : (e \ S).card = 3 - j := by
    have h := card_inter_add_card_sdiff e S
    rw [P.triple_card he] at h
    change j + (e \ S).card = 3 at h
    omega
  change ((V.powersetCard k).filter _).card = extHits _ _ j
  unfold extHits
  split
  next hj =>
    have heq : ((V.powersetCard k).filter (fun R => (e ∩ (S ∪ R)).card = 2)) =
        (V.powersetCard k).filter (fun R => (R ∩ (e \ S)).card = 2-j) := by
      apply filter_congr
      intro R hR
      rw [added_points_hits S R e (mem_powersetCard.mp hR).1]
      change j + _ = 2 ↔ _
      omega
    rw [heq, card_powersetCard_inter_eq V (e \ S) (fun _ hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩), hC, hV]
    rfl
  next hj =>
    apply card_eq_zero.mpr (filter_eq_empty_iff.mpr ?_)
    intro R hR hbad
    rw [added_points_hits S R e (mem_powersetCard.mp hR).1] at hbad
    change j + _ = 2 at hbad
    omega

private lemma Pack.extMean_gives_cut (P : Pack) (S : Finset Point) (k : ℕ)
    (hk : S.card+k=7)
    (hm : (∑ j ∈ range 4, (P.baseHits S j).card * extHits (15-S.card) k j) <
      3 * (15-S.card).choose k) : ∃ c : Cut, P.aawCount c ≤ 2 := by
  let V := univ \ S
  let F := V.powersetCard k
  have hV : V.card = 15-S.card := by rw [card_sdiff_of_subset (subset_univ S)]; rfl
  by_contra! hn
  have hsum : 3 * F.card ≤ ∑ R ∈ F, (P.triples.filter (fun e => (e ∩ (S ∪ R)).card = 2)).card := by
    calc
      _ = ∑ _R ∈ F, (3 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro R hR
        obtain ⟨hs, hc⟩ := mem_powersetCard.mp hR
        have hD : Disjoint S R := disjoint_left.mpr fun x hx hy => (mem_sdiff.mp (hs hy)).2 hx
        let c : Cut := ⟨S ∪ R, by rw [card_union_of_disjoint hD, hc, hk]⟩
        have hsub : P.aaw c ⊆ P.triples.filter (fun e => (e ∩ (S ∪ R)).card = 2) := by
          intro e he
          obtain ⟨ht, hea⟩ := mem_filter.mp he
          exact mem_filter.mpr ⟨ht, hea.1⟩
        exact (Nat.succ_le_of_lt (hn c)).trans (card_le_card hsub)
  have hEq : (∑ R ∈ F, (P.triples.filter (fun e => (e ∩ (S ∪ R)).card = 2)).card) =
      (∑ e ∈ P.triples, ((F.filter fun R => (e ∩ (S ∪ R)).card = 2).card)) := by
    simp_rw [card_eq_sum_ones, sum_filter]
    rw [sum_comm]
  rw [hEq, show F.card = (15-S.card).choose k by rw [card_powersetCard, hV]] at hsum
  have hEq' : (∑ e ∈ P.triples, (F.filter fun R => (e ∩ (S ∪ R)).card = 2).card) =
      (∑ e ∈ P.triples, extHits (15-S.card) k (e ∩ S).card) := by
    apply sum_congr rfl
    intro e he
    exact P.extHits_count S k he
  rw [hEq', P.baseHits_weight] at hsum
  omega

/-- Six-point base criterion, stated in terms of intersections with the base. -/
theorem Pack.cut_of_six_base (P : Pack) (S : Finset Point) (hs : S.card = 6)
    (h0 : 1 ≤ (P.baseHits S 0).card) (h2 : (P.baseHits S 2).card ≤ 1)
    (h3 : 2 ≤ (P.baseHits S 3).card) : ∃ c : Cut, P.aawCount c ≤ 2 := by
  have ht := P.baseHits_total S
  apply P.extMean_gives_cut S 1 (by omega)
  rw [hs]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [show extHits (15-6) 1 0 = 0 from by decide +kernel,
      show extHits (15-6) 1 1 = 2 from by decide +kernel,
      show extHits (15-6) 1 2 = 8 from by decide +kernel,
      show extHits (15-6) 1 3 = 0 from by decide +kernel,
      show 3 * (15-6:ℕ).choose 1 = 27 from by decide +kernel]
  omega

/-- Five-point base criterion, with explicit bridge and single-hit bounds. -/
theorem Pack.cut_of_five_base (P : Pack) (S : Finset Point) (hs : S.card = 5)
    (h12 : (P.baseHits S 1).card + 2*(P.baseHits S 2).card ≤ 7)
    (h2 : (P.baseHits S 2).card ≤ 1)
    (h3 : 2 ≤ (P.baseHits S 3).card) : ∃ c : Cut, P.aawCount c ≤ 2 := by
  have ht := P.baseHits_total S
  apply P.extMean_gives_cut S 2 (by omega)
  rw [hs]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [show extHits (15-5) 2 0 = 3 from by decide +kernel,
      show extHits (15-5) 2 1 = 16 from by decide +kernel,
      show extHits (15-5) 2 2 = 36 from by decide +kernel,
      show extHits (15-5) 2 3 = 0 from by decide +kernel,
      show 3 * (15-5:ℕ).choose 2 = 135 from by decide +kernel]
  omega

end EFLF3.WeakCut
