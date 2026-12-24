module

public import EFLF3.WeakCut.B0WWWGraph
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace EFLF3.WeakCut
open Finset

abbrev WWWSelections (W T : Finset Point) := T.powersetCard 2 ×ˢ (W \ T).powersetCard 2
abbrev WWWEnter (u : Finset Point × Finset Point) := u.1 ∪ u.2

private theorem WWW_selection_mem {W T : Finset Point} (hT : T ⊆ W)
    {u : Finset Point × Finset Point} (hu : u ∈ WWWSelections W T) :
    WWWEnter u ∈ W.powersetCard 4 ∧ (T ∩ WWWEnter u).card = 2 := by
  obtain ⟨hu₁,hu₂⟩ := mem_product.mp hu
  obtain ⟨hs₁,hc₁⟩ := mem_powersetCard.mp hu₁
  obtain ⟨hs₂,hc₂⟩ := mem_powersetCard.mp hu₂
  have hd : Disjoint u.1 u.2 := disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp (hs₂ hy)).2 (hs₁ hx)
  have hTD : T ∩ u.2 = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx =>
    (mem_sdiff.mp (hs₂ (mem_inter.mp hx).2)).2 (mem_inter.mp hx).1
  refine ⟨mem_powersetCard.mpr ⟨union_subset (hs₁.trans hT) (hs₂.trans sdiff_subset),?_⟩,?_⟩
  · rw [card_union_of_disjoint hd,hc₁,hc₂]
  · rw [inter_union_distrib_left,inter_eq_right.mpr hs₁,hTD,union_empty,hc₁]

private theorem WWWSelections_card {W T : Finset Point} (hW : W.card = 8) (hT : T ⊆ W)
    (hT3 : T.card = 3) : (WWWSelections W T).card = 30 := by
  have hD : (W \ T).card = 5 := by rw [card_sdiff_of_subset hT,hW,hT3]
  rw [card_product,card_powersetCard,card_powersetCard,hT3,hD]
  decide

private theorem WWW_both_count {W T e : Finset Point} (heW : e ⊆ W) (he2 : e.card ≤ 2) :
    ((WWWSelections W T).filter fun u => e ⊆ WWWEnter u).card =
    (T.card - (e ∩ T).card).choose (2-(e ∩ T).card) *
    ((W \ T).card - (e \ T).card).choose (2-(e \ T).card) := by
  have hEq : (WWWSelections W T).filter (fun u => e ⊆ WWWEnter u) =
      (WWWSelections W T).filter (fun u => e ∩ T ⊆ u.1 ∧ e \ T ⊆ u.2) := by
    apply filter_congr
    intro u hu
    obtain ⟨h₁,h₂⟩ := mem_product.mp hu
    let ht := (mem_powersetCard.mp h₁).1
    let hd := (mem_powersetCard.mp h₂).1
    constructor
    · intro hh
      constructor
      · intro x hx
        exact (mem_union.mp (hh (mem_inter.mp hx).1)).resolve_right fun J => (mem_sdiff.mp (hd J)).2 (mem_inter.mp hx).2
      · intro x hx
        exact (mem_union.mp (hh (mem_sdiff.mp hx).1)).resolve_left fun J => (mem_sdiff.mp hx).2 (ht J)
    · rintro ⟨ha,hb⟩ x hx
      by_cases h : x ∈ T
      · exact mem_union_left _ (ha (mem_inter.mpr ⟨hx,h⟩))
      · exact mem_union_right _ (hb (mem_sdiff.mpr ⟨hx,h⟩))
  rw [hEq,filter_product,card_product,card_filter_powersetCard_subset,card_filter_powersetCard_subset]
  · exact fun x hx => mem_sdiff.mpr ⟨heW (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
  · exact (card_le_card sdiff_subset).trans he2
  · exact inter_subset_right
  · exact (card_le_card inter_subset_left).trans he2

private theorem WWW_single_count {W T : Finset Point} {x : Point}
    (hW : W.card = 8) (hT : T ⊆ W) (hT3 : T.card = 3) (hx : x ∈ W) :
    ((WWWSelections W T).filter fun u => x ∈ WWWEnter u).card =
      if x ∈ T then 20 else 12 := by
  have hD : (W \ T).card = 5 := by rw [card_sdiff_of_subset hT,hW,hT3]
  have h := WWW_both_count (e := {x}) (T := T) (singleton_subset_iff.mpr hx) (by rw [card_singleton]; decide)
  rw [hT3,hD] at h
  simp only [singleton_subset_iff] at h
  by_cases H : x ∈ T
  · have hI : ({x} : Finset Point) ∩ T = {x} := inter_eq_left.mpr (singleton_subset_iff.mpr H)
    have hF : ({x} : Finset Point) \ T = ∅ := sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr H)
    rw [hI,hF,card_singleton,card_empty] at h
    rw [ite_eq_left H]; exact h
  · have hd : Disjoint ({x} : Finset Point) T := disjoint_left.mpr (fun y hy hyt => H ((mem_singleton.mp hy) ▸ hyt))
    rw [disjoint_iff_inter_eq_empty.mp hd,sdiff_eq_left.mpr hd,card_empty,card_singleton] at h
    rw [ite_eq_right H]; exact h

/-- Exact blue-inside frequencies in the balanced T-conditioned mean: 8 if
one endpoint is in T, 3 if neither is. Pairs inside T are excluded. -/
theorem WWW_blue_pair_count {W T e : Finset Point} (hW : W.card = 8) (hT : T ⊆ W)
    (hT3 : T.card = 3) (he : e ∈ W.powersetCard 2) (hAvoid : ¬ e ⊆ T) :
    ((WWWSelections W T).filter fun u => e ⊆ WWWEnter u).card =
      if Disjoint e T then 3 else 8 := by
  obtain ⟨heW,he2⟩ := mem_powersetCard.mp he
  have hD : (W \ T).card = 5 := by rw [card_sdiff_of_subset hT,hW,hT3]
  have h := WWW_both_count (T := T) heW (by omega)
  rw [hT3,hD] at h
  by_cases hDis : Disjoint e T
  · rw [disjoint_iff_inter_eq_empty.mp hDis,sdiff_eq_left.mpr hDis,card_empty,he2] at h
    simpa [hDis] using h
  · have hI : 0 < (e ∩ T).card := card_pos.mpr (ne_empty_iff_nonempty.mp (fun H => hDis (disjoint_iff_inter_eq_empty.mpr H)))
    have hJ : 0 < (e \ T).card := card_pos.mpr (sdiff_nonempty.mpr hAvoid)
    have ht := card_inter_add_card_sdiff e T
    have h₁ : (e ∩ T).card = 1 := by omega
    have h₂ : (e \ T).card = 1 := by omega
    rw [h₁,h₂] at h
    simpa [hDis] using h

#print axioms WWW_blue_pair_count


/-- Exact red-crossing frequencies in the balanced T-conditioned mean:
16 if one endpoint is in T, 18 if neither is. -/
theorem WWW_red_pair_count {W T e : Finset Point} (hW : W.card = 8) (hT : T ⊆ W)
    (hT3 : T.card = 3) (he : e ∈ W.powersetCard 2) (hAvoid : ¬ e ⊆ T) :
    ((WWWSelections W T).filter fun u => (e ∩ WWWEnter u).card = 1).card =
      if Disjoint e T then 18 else 16 := by
  classical
  obtain ⟨heW,he2⟩ := mem_powersetCard.mp he
  let N := WWWSelections W T
  have hSimple (u : Finset Point × Finset Point) : (e ∩ WWWEnter u).card =
      (if (e ∩ WWWEnter u).card = 1 then 1 else 0) + 2 * (if e ⊆ WWWEnter u then 1 else 0) := by
    have hl : (e ∩ WWWEnter u).card ≤ 2 := he2 ▸ card_le_card inter_subset_left
    have heq : e ⊆ WWWEnter u ↔ (e ∩ WWWEnter u).card = 2 := by
      constructor
      · intro H
        rw [inter_eq_left.mpr H,he2]
      · intro H
        exact inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (by omega))
    by_cases H : e ⊆ WWWEnter u
    · simp [H,he2]
    · have hn₂ := mt heq.mpr H
      by_cases h₁ : (e ∩ WWWEnter u).card = 1
      · simp [H,h₁]
      · have hz : (e ∩ WWWEnter u).card = 0 := by omega
        simp [H,hz]
  have hA : (∑ u ∈ N, (e ∩ WWWEnter u).card) =
      (N.filter fun u => (e ∩ WWWEnter u).card = 1).card +
      2 * (N.filter fun u => e ⊆ WWWEnter u).card := by
    calc
      _ = ∑ u ∈ N, ((if (e ∩ WWWEnter u).card = 1 then 1 else 0) + 2 * (if e ⊆ WWWEnter u then 1 else 0)) :=
        sum_congr rfl (fun u _ => hSimple u)
      _ = _ := by
        rw [sum_add_distrib,← mul_sum]
        rw [← sum_filter,← card_eq_sum_ones,← sum_filter,← card_eq_sum_ones]
  have hInter (s : Finset Point) : e ∩ s = e.filter (· ∈ s) := by ext x; simp
  have hB : (∑ u ∈ N, (e ∩ WWWEnter u).card) =
      20 * (e ∩ T).card + 12 * (e \ T).card := by
    calc
      _ = ∑ u ∈ N, ∑ x ∈ e, if x ∈ WWWEnter u then (1 : ℕ) else 0 := by
        exact sum_congr rfl fun u _ => by rw [hInter,card_eq_sum_ones,sum_filter]
      _ = ∑ x ∈ e, ∑ u ∈ N, if x ∈ WWWEnter u then (1 : ℕ) else 0 := sum_comm
      _ = ∑ x ∈ e, if x ∈ T then 20 else 12 := by
        apply sum_congr rfl
        intro x hx
        rw [← sum_filter,← card_eq_sum_ones]
        exact WWW_single_count hW hT hT3 (heW hx)
      _ = _ := by
        rw [hInter]
        have hSD : e \ T = e.filter (· ∉ T) := by ext x; simp
        rw [hSD]
        simp only [card_eq_sum_ones,sum_filter]
        rw [mul_sum,mul_sum,← sum_add_distrib]
        apply sum_congr rfl
        intro x _
        by_cases hx : x ∈ T <;> simp [hx]
  have hBlue := WWW_blue_pair_count hW hT hT3 he hAvoid
  change (N.filter fun u => e ⊆ WWWEnter u).card = _ at hBlue
  rw [hBlue] at hA
  change (N.filter fun u => (e ∩ WWWEnter u).card = 1).card = _
  by_cases hDis : Disjoint e T
  · rw [disjoint_iff_inter_eq_empty.mp hDis,sdiff_eq_left.mpr hDis,card_empty,he2] at hB
    rw [ite_eq_left hDis] at hA ⊢
    omega
  · have hI : 0 < (e ∩ T).card := card_pos.mpr (ne_empty_iff_nonempty.mp (fun H => hDis (disjoint_iff_inter_eq_empty.mpr H)))
    have hJ : 0 < (e \ T).card := card_pos.mpr (sdiff_nonempty.mpr hAvoid)
    have ht := card_inter_add_card_sdiff e T
    have h₁ : (e ∩ T).card = 1 := by omega
    have h₂ : (e \ T).card = 1 := by omega
    rw [h₁,h₂] at hB
    rw [ite_eq_right hDis] at hA ⊢
    omega

#print axioms WWW_red_pair_count


/-- Signed cost plus the contribution of one old WWW triple. -/
def wwwSignedCost (T : Finset Point) (R B : Finset (Finset Point)) (U : Finset Point) : ℕ :=
  (if (T ∩ U).card = 2 then 1 else 0) + signedCost R B U

/-- Exact balanced sum over entering two points of T and two outside. -/
theorem WWW_balanced_sum {W T : Finset Point} {R B : Finset (Finset Point)}
    (hW : W.card = 8) (hT : T ⊆ W) (hT3 : T.card = 3)
    (hR : R ⊆ W.powersetCard 2) (hB : B ⊆ W.powersetCard 2)
    (hRavoid : ∀ e ∈ R, ¬ e ⊆ T) (hBavoid : ∀ e ∈ B, ¬ e ⊆ T) :
    (∑ u ∈ WWWSelections W T, wwwSignedCost T R B (WWWEnter u)) +
        2 * (R.filter fun e => ¬ Disjoint e T).card + 5 * (B.filter fun e => Disjoint e T).card =
      30 + 18 * R.card + 8 * B.card := by
  classical
  let N := WWWSelections W T
  let Cr (e : Finset Point) := (N.filter fun u => (e ∩ WWWEnter u).card = 1).card
  let Cb (e : Finset Point) := (N.filter fun u => e ⊆ WWWEnter u).card
  have hr : (∑ u ∈ N, (R.filter fun e => (e ∩ WWWEnter u).card = 1).card) = ∑ e ∈ R, Cr e := by
    simp only [Cr,card_eq_sum_ones,sum_filter]
    exact sum_comm
  have hb : (∑ u ∈ N, (B.filter fun e => e ⊆ WWWEnter u).card) = ∑ e ∈ B, Cb e := by
    simp only [Cb,card_eq_sum_ones,sum_filter]
    exact sum_comm
  have hrSum : (∑ e ∈ R, Cr e) + 2 * (R.filter fun e => ¬ Disjoint e T).card = 18 * R.card := by
    calc
      _ = ∑ e ∈ R, (Cr e + 2 * (if ¬ Disjoint e T then 1 else 0)) := by
        rw [sum_add_distrib,← mul_sum]
        congr 1
        rw [← sum_filter,← card_eq_sum_ones]
      _ = R.card * 18 := by
        apply sum_const_nat
        intro e he
        have H : Cr e = if Disjoint e T then 18 else 16 := WWW_red_pair_count hW hT hT3 (hR he) (hRavoid e he)
        by_cases J : Disjoint e T <;> simp [H,J]
      _ = _ := Nat.mul_comm _ _
  have hbSum : (∑ e ∈ B, Cb e) + 5 * (B.filter fun e => Disjoint e T).card = 8 * B.card := by
    calc
      _ = ∑ e ∈ B, (Cb e + 5 * (if Disjoint e T then 1 else 0)) := by
        rw [sum_add_distrib,← mul_sum]
        congr 1
        rw [← sum_filter,← card_eq_sum_ones]
      _ = B.card * 8 := by
        apply sum_const_nat
        intro e he
        have H : Cb e = if Disjoint e T then 3 else 8 := WWW_blue_pair_count hW hT hT3 (hB he) (hBavoid e he)
        by_cases J : Disjoint e T <;> simp [H,J]
      _ = _ := Nat.mul_comm _ _
  have h₁ : (∑ u ∈ N, if (T ∩ WWWEnter u).card = 2 then (1 : ℕ) else 0) = 30 := by
    rw [sum_const_nat (fun u hu => ite_eq_left (WWW_selection_mem hT hu).2),WWWSelections_card hW hT hT3]
  change (∑ u ∈ N, wwwSignedCost T R B (WWWEnter u)) + _ + _ = _
  simp only [wwwSignedCost,signedCost,sum_add_distrib]
  rw [h₁,hr,hb]
  omega

/-- A strict balanced mean supplies a four-set of cost one or two. -/
theorem WWW_witness_of_strict_mean {W T : Finset Point} {R B : Finset (Finset Point)}
    (hW : W.card = 8) (hT : T ⊆ W) (hT3 : T.card = 3)
    (hR : R ⊆ W.powersetCard 2) (hB : B ⊆ W.powersetCard 2)
    (hRavoid : ∀ e ∈ R, ¬ e ⊆ T) (hBavoid : ∀ e ∈ B, ¬ e ⊆ T)
    (hStrict : 30 + 18 * R.card + 8 * B.card < 90 +
      2 * (R.filter fun e => ¬ Disjoint e T).card + 5 * (B.filter fun e => Disjoint e T).card) :
    ∃ U ∈ W.powersetCard 4, wwwSignedCost T R B U = 1 ∨ wwwSignedCost T R B U = 2 := by
  classical
  let N := WWWSelections W T
  by_contra H
  have hLower : ∀ u ∈ N, 3 ≤ wwwSignedCost T R B (WWWEnter u) := by
    intro u hu
    have ⟨hU,hContact⟩ := WWW_selection_mem hT hu
    have h₁ : wwwSignedCost T R B (WWWEnter u) ≠ 1 := fun J => H ⟨_,hU,Or.inl J⟩
    have h₂ : wwwSignedCost T R B (WWWEnter u) ≠ 2 := fun J => H ⟨_,hU,Or.inr J⟩
    have hPos : 0 < wwwSignedCost T R B (WWWEnter u) := by simp [wwwSignedCost,hContact]
    omega
  have hl := sum_le_sum hLower
  rw [sum_const_nat (fun _ _ => rfl),WWWSelections_card hW hT hT3] at hl
  have hc := WWW_balanced_sum hW hT hT3 hR hB hRavoid hBavoid
  change _ + _ < 90 + _ + _ at hStrict
  change 30 * 3 ≤ ∑ u ∈ WWWSelections W T, wwwSignedCost T R B (WWWEnter u) at hl
  omega

#print axioms WWW_balanced_sum
#print axioms WWW_witness_of_strict_mean

end EFLF3.WeakCut
