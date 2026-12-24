module

public import EFLF3.WeakCut.B0RedOrientation
public import EFLF3.WeakCut.B0SingleExchange

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- An entering point whose old marks all had the removed point as anchor creates no new mark contributions. -/
theorem Pack.r_singleExchange_marks_at_removed (P : Pack) (c : Cut) {a w : Point}
    (hr : P.r c = 0) (ha : a ∈ c.A) (hw : w ∉ c.A)
    (hm : ∀ e ∈ P.byACard c 1, w ∈ e → a ∈ e) :
    P.r (c.singleExchange ha hw) = P.pureARow c a := by
  have h2empty : P.byACard c 2 = ∅ := by
    apply Finset.card_eq_zero.mp
    rw [← P.aaw_eq_byACard c]
    exact hr
  unfold Pack.r Pack.aawCount Pack.pureARow
  rw [P.aaw_eq_byACard]
  congr 1
  ext e
  simp only [Pack.byACard, mem_filter, and_assoc]
  refine and_congr_right fun he => ?_
  have hcard : e.card = 3 := P.card_each ⟨e, he⟩
  have hle : (e ∩ c.A).card ≤ 3 := hcard ▸ card_le_card inter_subset_left
  have hne : (e ∩ c.A).card ≠ 2 := by
    intro H
    have hm : e ∈ P.byACard c 2 := mem_filter.mpr ⟨he, H⟩
    rw [h2empty] at hm
    exact notMem_empty e hm
  have hsplit : (e ∩ c.A).card = 0 ∨ (e ∩ c.A).card = 1 ∨ (e ∩ c.A).card = 3 := by omega
  change (e ∩ insert w (c.A.erase a)).card = 2 ↔ _
  by_cases hwe : w ∈ e
  · rw [inter_insert_of_mem hwe, inter_erase,
      card_insert_of_notMem (by simp [hw])]
    have hnotthree : (e ∩ c.A).card ≠ 3 := by
      intro H
      have heq : e ∩ c.A = e := eq_of_subset_of_card_le inter_subset_left (by omega)
      exact hw (mem_inter.mp (heq ▸ hwe)).2
    have hn : ¬ ((e ∩ c.A).card = 3) := hnotthree
    simp only [hn]
    by_cases H1 : (e ∩ c.A).card = 1
    · have hae : a ∈ e := hm e (mem_filter.mpr ⟨he,H1⟩) hwe
      rw [card_erase_of_mem (mem_inter.mpr ⟨hae,ha⟩),H1]
      simp
    · have hzero : (e ∩ c.A).card = 0 := by omega
      have hz : e ∩ c.A = ∅ := Finset.card_eq_zero.mp hzero
      simp [hz]
  · rw [inter_insert_of_notMem hwe, inter_erase]
    by_cases hae : a ∈ e
    · rw [card_erase_of_mem (mem_inter.mpr ⟨hae, ha⟩)]
      simp only [hae, and_true]
      omega
    · rw [erase_eq_of_notMem (fun h => hae (mem_inter.mp h).1)]
      simp [hae, hne]


#print axioms Pack.r_singleExchange_marks_at_removed


/-- The same pair of distinct vertices cannot occur on two packed triples. -/
private theorem Pack.centerPair_unique (P : Pack) {e f : Triple} (he : e ∈ P.triples)
    (hf : f ∈ P.triples) {x y : Point} (hxy : x ≠ y)
    (hx : x ∈ e) (hy : y ∈ e) (hx' : x ∈ f) (hy' : y ∈ f) : e = f := by
  by_contra H
  have hs : ({x,y} : Finset Point) ⊆ e ∩ f := insert_subset_iff.mpr
    ⟨mem_inter.mpr ⟨hx,hx'⟩,singleton_subset_iff.mpr (mem_inter.mpr ⟨hy,hy'⟩)⟩
  have hcard := card_le_card hs
  rw [card_pair hxy] at hcard
  have hl := P.linear ⟨e,he⟩ ⟨f,hf⟩ (by simpa using H)
  change (e ∩ f).card ≤ 1 at hl
  omega

/-- When seven AWW triples share a W center, each A point is the anchor of
exactly one star edge. Swapping the anchor of small pure degree with its leaf
lands in the B0 target. -/
theorem Pack.zeroToPositive_of_centered_seven_marks (P : Pack) (c : Cut) {z : Point}
    (hr : P.r c = 0) (hp : 1 ≤ P.p c) (hp' : P.p c ≤ 6) (hh : P.h c = 7)
    (hzW : z ∈ c.W) (hcenter : ∀ e ∈ P.byACard c 1, z ∈ e) : P.B0Target := by
  classical
  let F := P.byACard c 1
  have hFc : F.card = 7 := hh
  have hzA := (mem_sdiff.mp hzW).2
  have hTp : ∀ e ∈ F, e ∈ P.triples := fun _ he => (mem_filter.mp he).1
  have hA1 : ∀ e ∈ F, (e ∩ c.A).card = 1 := fun _ he => (mem_filter.mp he).2
  let I := F.image (fun e => e ∩ c.A)
  have hInj : Set.InjOn (fun e : Triple => e ∩ c.A) (↑F : Set Triple) := by
    intro e he f hf hEq
    have HE := hA1 e he
    obtain ⟨a,ha⟩ := card_eq_one.mp HE
    have hAe := mem_inter.mp (ha.symm ▸ mem_singleton_self a)
    change e ∩ c.A = f ∩ c.A at hEq
    have hAf : a ∈ f := (mem_inter.mp (hEq ▸ mem_inter.mpr hAe)).1
    have hza : z ≠ a := fun H => hzA (H.symm ▸ hAe.2)
    exact P.centerPair_unique (hTp e he) (hTp f hf) hza
      (hcenter e he) hAe.1 (hcenter f hf) hAf
  have hIc : I.card = 7 := by change (F.image _).card = _; rw [card_image_of_injOn hInj,hFc]
  have hI : I ⊆ c.A.powersetCard 1 := by
    intro t ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    exact mem_powersetCard.mpr ⟨inter_subset_right,hA1 e he⟩
  have hEq : I = c.A.powersetCard 1 := by
    apply eq_of_subset_of_card_le hI
    rw [card_powersetCard,c.card_A,hIc]
    decide
  obtain ⟨a,ha,hde⟩ := P.exists_small_pureARow c hp hp'
  have hsa : {a} ∈ I := by rw [hEq]; exact mem_powersetCard.mpr ⟨singleton_subset_iff.mpr ha,card_singleton a⟩
  obtain ⟨e,he,hE⟩ := mem_image.mp hsa
  have hPair : ({a,z} : Finset Point) ⊆ e := insert_subset_iff.mpr
    ⟨(mem_inter.mp (hE.symm ▸ mem_singleton_self a)).1,singleton_subset_iff.mpr (hcenter e he)⟩
  have h3 := P.card_each ⟨e,hTp e he⟩
  change e.card = 3 at h3
  have hp2 : ({a,z} : Finset Point).card = 2 := card_pair (fun H => hzA (H ▸ ha))
  have hSub : ¬ e ⊆ {a,z} := fun H => by have hh' := card_le_card H; rw [hp2] at hh'; omega
  obtain ⟨w,hw⟩ := sdiff_nonempty.mpr hSub
  have ⟨hwe,hwp⟩ := mem_sdiff.mp hw
  have hwa : w ≠ a := fun H => hwp (H ▸ mem_insert_self a ({z} : Finset Point))
  have hwz : w ≠ z := fun H => hwp (H ▸ (mem_insert_of_mem (mem_singleton_self z) : z ∈ ({a,z} : Finset Point)))
  have hwA : w ∉ c.A := fun H => hwa (mem_singleton.mp (hE ▸ mem_inter.mpr ⟨hwe,H⟩))
  have hm : ∀ f ∈ P.byACard c 1, w ∈ f → a ∈ f := by
    intro f hf hwf
    have H := P.centerPair_unique (hTp e he) (hTp f hf) hwz hwe (hcenter e he) hwf (hcenter f hf)
    exact H ▸ hPair (mem_insert_self _ _)
  exact ⟨c.singleExchange ha hwA,by rwa [P.r_singleExchange_marks_at_removed c hr ha hwA hm]⟩

#print axioms Pack.zeroToPositive_of_centered_seven_marks

private theorem commonPoint_of_four_edges {F : Finset (Finset Point)} (hF : 4 ≤ F.card)
    (h₂ : ∀ e ∈ F, e.card = 2) (hmeet : ∀ e ∈ F, ∀ f ∈ F, ¬ Disjoint e f) :
    ∃ a : Point, ∀ e ∈ F, a ∈ e := by
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < F.card by omega)
  have hpos : 0 < (F.erase e).card := by rw [card_erase_of_mem he]; omega
  obtain ⟨f,hf'⟩ := card_pos.mp hpos
  obtain ⟨hne,hf⟩ := mem_erase.mp hf'
  have hin : (e ∩ f).Nonempty := ne_empty_iff_nonempty.mp
    (fun H => hmeet e he f hf (disjoint_iff_inter_eq_empty.mpr H))
  obtain ⟨a,ha⟩ := hin
  have hae := (mem_inter.mp ha).1
  have haf := (mem_inter.mp ha).2
  have he' : (e.erase a).card = 1 := by rw [card_erase_of_mem hae,h₂ e he]
  have hf' : (f.erase a).card = 1 := by rw [card_erase_of_mem haf,h₂ f hf]
  obtain ⟨b,hb⟩ := card_eq_one.mp he'
  obtain ⟨c,hc⟩ := card_eq_one.mp hf'
  have heq : ({a,b} : Finset Point) = e := by rw [← hb,insert_erase hae]
  have hfq : ({a,c} : Finset Point) = f := by rw [← hc,insert_erase haf]
  have hab : a ≠ b := by
    have H : b ∈ e.erase a := hb.symm ▸ mem_singleton_self b
    exact (mem_erase.mp H).1.symm
  have hac : a ≠ c := by
    have H : c ∈ f.erase a := hc.symm ▸ mem_singleton_self c
    exact (mem_erase.mp H).1.symm
  have hbc : b ≠ c := by
    intro H
    subst c
    exact hne (hfq.symm.trans heq)
  refine ⟨a,fun g hg => ?_⟩
  by_contra hga
  have hgb : b ∈ g := by
    by_contra H
    apply hmeet e he g hg
    rw [← heq]
    exact disjoint_left.mpr fun x hx hxg => by
      rcases (mem_insert.mp hx) with rfl | J
      · exact hga hxg
      · exact H ((mem_singleton.mp J) ▸ hxg)
  have hgc : c ∈ g := by
    by_contra H
    apply hmeet f hf g hg
    rw [← hfq]
    exact disjoint_left.mpr fun x hx hxg => by
      rcases (mem_insert.mp hx) with rfl | J
      · exact hga hxg
      · exact H ((mem_singleton.mp J) ▸ hxg)
  have hEq : ({b,c} : Finset Point) = g := by
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨hgb,singleton_subset_iff.mpr hgc⟩
    · rw [card_pair hbc,h₂ g hg]
  have hSub : F ⊆ {e,f,g} := by
    intro k hk
    have hm (u v : Point) (l : Finset Point) (hl : l ∈ F) (hL : ({u,v} : Finset Point) = l) :
        u ∈ k ∨ v ∈ k := by
      by_contra H
      apply hmeet l hl k hk
      rw [← hL]
      push Not at H
      exact disjoint_left.mpr fun x hx hxk => by
        rcases (mem_insert.mp hx) with rfl | J
        · exact H.1 hxk
        · exact H.2 ((mem_singleton.mp J) ▸ hxk)
    have hAB := hm a b e he heq
    have hAC := hm a c f hf hfq
    have hBC := hm b c g hg hEq
    have iden (u v : Point) (hUV : u ≠ v) (hu : u ∈ k) (hv : v ∈ k) : ({u,v} : Finset Point) = k := by
      apply eq_of_subset_of_card_le
      · exact insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩
      · rw [card_pair hUV,h₂ k hk]
    have H : k = e ∨ k = f ∨ k = g := by
      by_cases H : a ∈ k
      · rcases hBC with J | J
        · exact Or.inl ((iden a b hab H J).symm.trans heq)
        · exact Or.inr (Or.inl ((iden a c hac H J).symm.trans hfq))
      · exact Or.inr (Or.inr ((iden b c hbc (hAB.resolve_left H) (hAC.resolve_left H)).symm.trans hEq))
    simpa only [mem_insert,mem_singleton] using H
  have hbound := card_le_card hSub
  have hd : ({e,f,g} : Finset (Finset Point)).card ≤ 3 := by
    have h₁ := card_insert_le e ({f,g} : Finset (Finset Point))
    have h₂ := card_insert_le f ({g} : Finset (Finset Point))
    rw [card_singleton] at h₂
    omega
  omega


/-- The (6,7,0) B0 field under the explicit hypothesis of a retained AAA
with at most two anchored marks. This hypothesis is not yet automatic. -/
theorem Pack.zeroToPositive_of_p_six_h_seven_le_two_red (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 6) (hh : P.h c = 7)
    {S : Finset Point} (hS : S ∈ P.byACard c 3) (hSc : (P.retainedMarks c S).card ≤ 2) :
    P.B0Target := by
  classical
  have ht := P.tally c
  have hq : P.q c = 0 := by omega
  let R := P.markRed c S
  let B := P.markBlue c S
  obtain ⟨hR,hB,hRB,hRc,hTot⟩ := P.markGraphs_spec c S
  change R ⊆ c.W.powersetCard 2 at hR
  change B ⊆ c.W.powersetCard 2 at hB
  change Disjoint R B at hRB
  change R.card + B.card = P.h c at hTot
  change R.card = _ at hRc
  have hfinish : (∃ U ∈ c.W.powersetCard 4, signedCost R B U = 1 ∨ signedCost R B U = 2) → P.B0Target := by
    rintro ⟨U,hU,hc⟩
    obtain ⟨hUW,hU4⟩ := mem_powersetCard.mp hU
    refine ⟨c.retainAndEnter S U (P.pureAAASubset c hS) hUW
      (P.card_each ⟨S,(mem_filter.mp hS).1⟩) hU4,?_⟩
    rwa [P.r_of_signedGraph c S U hr hq hS hUW hU4]
  by_cases hRpos : 0 < R.card
  · exact hfinish (signedCost_sevenEdges_one_or_two_red c.card_W hR hB hRB (hTot.trans hh) hRpos (by omega))
  have hR0 : R.card = 0 := by omega
  have hBc : B.card = 7 := by omega
  by_cases hD : ∃ e ∈ B, ∃ f ∈ B, Disjoint f e
  · obtain ⟨e,he,f,hf,hdf⟩ := hD
    have hne : f ≠ e := by
      intro J
      subst f
      exact (ne_of_gt (show 0 < e.card by rw [(mem_powersetCard.mp (hB he)).2]; decide)) (card_eq_zero.mpr (disjoint_self.mp hdf))
    have heq := signedCost_condition_blue c.card_W hR hB hRB he
    have hg : f ∈ (B.erase e).filter (fun g => Disjoint g e) := mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hf⟩,hdf⟩
    have hgpos := card_pos.mpr (show ((B.erase e).filter fun g => Disjoint g e).Nonempty from ⟨f,hg⟩)
    exact hfinish (signedCost_of_strict_blue c.card_W (hB he) he (by omega))
  have hmeet : ∀ e ∈ B, ∀ f ∈ B, ¬ Disjoint e f := fun e he f hf H => hD ⟨f,hf,e,he,H⟩
  obtain ⟨z,hz⟩ := commonPoint_of_four_edges (show 4 ≤ B.card by omega) (fun e he => (mem_powersetCard.mp (hB he)).2) hmeet
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < B.card by omega)
  have hzW := (mem_powersetCard.mp (hB hf)).1 (hz f hf)
  refine P.zeroToPositive_of_centered_seven_marks c hr (by omega) (by omega) hh hzW ?_
  intro e he
  have heB : c.markPair e ∈ B := by
    refine mem_image.mpr ⟨e,mem_filter.mpr ⟨he,?_⟩,rfl⟩
    intro H
    have hMem : c.markPair e ∈ R := mem_image.mpr ⟨e,mem_filter.mpr ⟨he,H⟩,rfl⟩
    rw [card_eq_zero.mp hR0] at hMem
    exact notMem_empty _ hMem
  exact (mem_inter.mp (hz _ heB)).1

#print axioms Pack.zeroToPositive_of_p_six_h_seven_le_two_red

end EFLF3.WeakCut
