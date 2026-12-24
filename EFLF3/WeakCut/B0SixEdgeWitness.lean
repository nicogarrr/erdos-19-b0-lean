module

public import EFLF3.WeakCut.B0SixEdgeAverage

@[expose] public section
namespace EFLF3.WeakCut
open Finset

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

private theorem exists_four_avoid {W F : Finset Point} {a : Point}
    (hW : W.card = 8) (hF : F.card ≤ 4) (ha : a ∈ W) (haF : a ∉ F) :
    ∃ U ∈ W.powersetCard 4, a ∈ U ∧ Disjoint U F := by
  let D := W \ insert a F
  have hG : (insert a F).card ≤ 5 := by have H := card_insert_le a F; omega
  have hR : (W ∩ insert a F).card ≤ 5 :=
    (card_le_card inter_subset_right).trans hG
  have hS := card_inter_add_card_sdiff W (insert a F)
  have hD : 3 ≤ D.card := by dsimp [D]; omega
  obtain ⟨K,hK⟩ := powersetCard_nonempty.mpr hD
  have ⟨hKD,hK3⟩ := mem_powersetCard.mp hK
  have haK : a ∉ K := fun H => (mem_sdiff.mp (hKD H)).2 (mem_insert_self _ _)
  refine ⟨insert a K,mem_powersetCard.mpr ⟨insert_subset_iff.mpr ⟨ha,hKD.trans sdiff_subset⟩,?_⟩,
    mem_insert_self _ _,?_⟩
  · rw [card_insert_of_notMem haK,hK3]
  · apply disjoint_left.mpr
    intro x hx hF'
    rcases mem_insert.mp hx with rfl | hxK
    · exact haF hF'
    · exact (mem_sdiff.mp (hKD hxK)).2 (mem_insert_of_mem hF')

private theorem cost_of_crossing_and_no_blue {W U g : Finset Point} {R B : Finset (Finset Point)}
    (hU : U ∈ W.powersetCard 4) (hr : R.card ≤ 2) (hg : g ∈ R)
    (hgU : (g ∩ U).card = 1) (hbU : ∀ e ∈ B, ¬ e ⊆ U) :
    ∃ V ∈ W.powersetCard 4, signedCost R B V = 1 ∨ signedCost R B V = 2 := by
  have hbe : B.filter (fun e => e ⊆ U) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    exact hbU e (mem_filter.mp he).1 (mem_filter.mp he).2
  have hl : 0 < (R.filter fun e => (e ∩ U).card = 1).card := card_pos.mpr ⟨g,mem_filter.mpr ⟨hg,hgU⟩⟩
  have hu : (R.filter fun e => (e ∩ U).card = 1).card ≤ R.card := card_le_card (filter_subset _ _)
  refine ⟨U,hU,?_⟩
  rw [signedCost,hbe,card_empty,Nat.add_zero]
  omega

private theorem signedCost_blueStar {W : Finset Point} {R B : Finset (Finset Point)}
    (hW : W.card = 8) (hr : R ⊆ W.powersetCard 2) (hr2 : R.card ≤ 2)
    (hrpos : 0 < R.card) {a : Point} (ha : ∀ e ∈ B, a ∈ e) :
    ∃ U ∈ W.powersetCard 4, signedCost R B U = 1 ∨ signedCost R B U = 2 := by
  obtain ⟨g,hg⟩ := card_pos.mp hrpos
  have ⟨hgW,hg2⟩ := mem_powersetCard.mp (hr hg)
  obtain ⟨x,y,hxy,hgEq⟩ := card_eq_two.mp hg2
  have hX : x ∈ g := hgEq.symm ▸ mem_insert_self _ _
  have hY : y ∈ g := hgEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have aux (x y : Point) (hne : x ≠ y) (hna : x ≠ a) (hxW : x ∈ W)
      (hEq : g = {x,y}) : ∃ U ∈ W.powersetCard 4, signedCost R B U = 1 ∨ signedCost R B U = 2 := by
    have hF : ({a,y} : Finset Point).card ≤ 4 := by
      have H := card_insert_le a ({y} : Finset Point)
      rw [card_singleton] at H
      omega
    have hn : x ∉ ({a,y} : Finset Point) := by simp [hna,hne]
    obtain ⟨U,hU,hxU,hDis⟩ := exists_four_avoid hW hF hxW hn
    have hyU : y ∉ U := fun H => disjoint_left.mp hDis H (mem_insert_of_mem (mem_singleton_self _))
    have haU : a ∉ U := fun H => disjoint_left.mp hDis H (mem_insert_self _ _)
    have hInt : g ∩ U = {x} := by
      rw [hEq]
      ext z
      simp only [mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨H,J⟩
        rcases H with rfl | rfl
        · rfl
        · exact False.elim (hyU J)
      · rintro rfl
        exact ⟨Or.inl rfl,hxU⟩
    exact cost_of_crossing_and_no_blue hU hr2 hg (by simp [hInt]) (fun e he H => haU (H (ha e he)))
  by_cases hx : x = a
  · exact aux y x hxy.symm (fun H => hxy (hx.trans H.symm)) (hgW hY) (by rw [hgEq,pair_comm])
  · exact aux x y hxy hx (hgW hX) hgEq

private theorem subset_of_meets_both {e f g : Finset Point} (hgf : g.card = 2)
    (hDis : Disjoint e f) (he : ¬ Disjoint g e) (hf : ¬ Disjoint g f) : g ⊆ e ∪ f := by
  have he' : (g ∩ e).Nonempty := ne_empty_iff_nonempty.mp
    (fun H => he (disjoint_iff_inter_eq_empty.mpr H))
  have hf' : (g ∩ f).Nonempty := ne_empty_iff_nonempty.mp
    (fun H => hf (disjoint_iff_inter_eq_empty.mpr H))
  obtain ⟨x,hx⟩ := he'
  obtain ⟨y,hy⟩ := hf'
  have hne : x ≠ y := by
    intro H
    subst y
    exact disjoint_left.mp hDis (mem_inter.mp hx).2 (mem_inter.mp hy).2
  have hh : ({x,y} : Finset Point) = g := by
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨(mem_inter.mp hx).1,singleton_subset_iff.mpr (mem_inter.mp hy).1⟩
    · rw [card_pair hne,hgf]
  rw [← hh]
  exact insert_subset_iff.mpr ⟨mem_union_left _ (mem_inter.mp hx).2,
    singleton_subset_iff.mpr (mem_union_right _ (mem_inter.mp hy).2)⟩

private theorem signedCost_supported_on_four {W V : Finset Point} {R B : Finset (Finset Point)}
    (hW : W.card = 8) (hV : V ⊆ W) (hV4 : V.card ≤ 4)
    (hr2 : R.card ≤ 2) (hR : ∀ e ∈ R, e ⊆ V ∧ e.card = 2)
    (hB : ∀ e ∈ B, e ⊆ V ∧ e.card = 2) (hRpos : 0 < R.card) :
    ∃ U ∈ W.powersetCard 4, signedCost R B U = 1 ∨ signedCost R B U = 2 := by
  obtain ⟨g,hg⟩ := card_pos.mp hRpos
  have ⟨hgV,hg2⟩ := hR g hg
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < g.card by omega)
  have hF : (V.erase a).card ≤ 4 := (card_erase_le).trans hV4
  obtain ⟨U,hU,haU,hDis⟩ := exists_four_avoid hW hF (hV (hgV ha)) (by simp)
  have hOne : V ∩ U = {a} := by
    ext x
    simp only [mem_inter,mem_singleton]
    constructor
    · rintro ⟨hxV,hxU⟩
      by_contra H
      exact disjoint_left.mp hDis hxU (mem_erase.mpr ⟨H,hxV⟩)
    · rintro rfl
      exact ⟨hgV ha,haU⟩
  have hgI : g ∩ U = {a} := by
    apply eq_of_subset_of_card_le
    · rw [← hOne]
      exact fun _ hx => mem_inter.mpr ⟨hgV (mem_inter.mp hx).1,(mem_inter.mp hx).2⟩
    · exact card_le_card (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha,haU⟩))
  refine cost_of_crossing_and_no_blue hU hr2 hg (by simp [hgI]) (fun e he h => ?_)
  have hsub : e ⊆ V ∩ U := fun _ hx => mem_inter.mpr ⟨(hB e he).1 hx,h hx⟩
  have H := card_le_card hsub
  rw [(hB e he).2,hOne,card_singleton] at H
  omega


/-- Signed-graph theorem underlying the (p,h,q)=(7,6,0) B0 slice. It is
proved by exact conditional counting and the star/four-support exceptions,
not by enumeration or a decision hook. -/
theorem signedCost_sixEdges_le_two_red {W : Finset Point} {R B : Finset (Finset Point)}
    (hW : W.card = 8) (hr : R ⊆ W.powersetCard 2) (hb : B ⊆ W.powersetCard 2)
    (hRB : Disjoint R B) (hsix : R.card + B.card = 6) (hr2 : R.card ≤ 2) :
    ∃ U ∈ W.powersetCard 4, signedCost R B U = 1 ∨ signedCost R B U = 2 := by
  classical
  by_contra H
  have hBd (e : Finset Point) (he : e ∈ B) :
      45 + 4 * ((B.erase e).filter fun g => Disjoint g e).card +
        2 * (R.filter fun g => Disjoint g e).card ≤ 15 + 5 * (B.card-1) + 10 * R.card := by
    have hN : ¬ (∑ K ∈ (W \ e).powersetCard 2, signedCost R B (e ∪ K)) < 45 :=
      fun hc => H (signedCost_of_strict_blue hW (hb he) he hc)
    have ht := signedCost_condition_blue hW hr hb hRB he
    omega
  obtain ⟨e₀,he₀⟩ := card_pos.mp (show 0 < B.card by omega)
  have hRpos : 0 < R.card := by
    have h := hBd e₀ he₀
    omega
  by_cases hR1 : R.card = 1
  · have hBlue (e : Finset Point) (he : e ∈ B) :
        ((B.erase e).filter fun g => Disjoint g e).card = 0 := by
      have h := hBd e he
      omega
    have hDis (e f : Finset Point) (he : e ∈ B) (hf : f ∈ B) : ¬ Disjoint e f := by
      intro hd
      have hne : f ≠ e := by
        intro H₀
        subst f
        obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [(mem_powersetCard.mp (hb he)).2]; decide)
        exact disjoint_left.mp hd hx hx
      have hm : f ∈ (B.erase e).filter (fun g => Disjoint g e) :=
        mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hf⟩,hd.symm⟩
      rw [card_eq_zero.mp (hBlue e he)] at hm
      exact notMem_empty _ hm
    have hStar : ∃ a : Point, ∀ e ∈ B, a ∈ e :=
      commonPoint_of_four_edges (by omega) (fun e he => (mem_powersetCard.mp (hb he)).2) (fun e he f hf => hDis e f he hf)
    obtain ⟨a,ha⟩ := hStar
    exact H (signedCost_blueStar hW hr hr2 hRpos ha)
  by_cases hBB : ∀ e ∈ B, ∀ f ∈ B, ¬ Disjoint e f
  · obtain ⟨a,ha⟩ := commonPoint_of_four_edges (by omega) (fun e he => (mem_powersetCard.mp (hb he)).2) hBB
    exact H (signedCost_blueStar hW hr hr2 hRpos ha)
  push Not at hBB
  obtain ⟨e,he,f,hf,hEF⟩ := hBB
  have hRtwo : R.card = 2 := by omega
  have hn : f ≠ e := by
    intro H₀
    subst f
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < e.card by rw [(mem_powersetCard.mp (hb he)).2]; decide)
    exact disjoint_left.mp hEF hx hx
  have hMeet (v w : Finset Point) (hv : v ∈ B) (hw : w ∈ B) (hvw : w ≠ v)
      (hD : Disjoint w v) :
      (∀ g ∈ R, ¬ Disjoint g v) ∧ (∀ g ∈ B, g ≠ v → g ≠ w → ¬ Disjoint g v) := by
    let L : Finset (Finset Point) := (B.erase v).filter fun g => Disjoint g v
    have hTL := hBd v hv
    change 45 + 4 * L.card + 2 * (R.filter fun g => Disjoint g v).card ≤ _ at hTL
    have hwL : w ∈ L := mem_filter.mpr ⟨mem_erase.mpr ⟨hvw,hw⟩,hD⟩
    have hLc : 0 < L.card := card_pos.mpr ⟨w,hwL⟩
    have hL : L.card ≤ 1 := by omega
    have hR0 : (R.filter fun g => Disjoint g v).card = 0 := by omega
    constructor
    · intro g hg hd
      have hm : g ∈ R.filter (fun g => Disjoint g v) := mem_filter.mpr ⟨hg,hd⟩
      rw [card_eq_zero.mp hR0] at hm
      exact notMem_empty _ hm
    · intro g hg hgv hgw hd
      have hgL : g ∈ L := mem_filter.mpr ⟨mem_erase.mpr ⟨hgv,hg⟩,hd⟩
      have hh : ({g,w} : Finset (Finset Point)) ⊆ L :=
        insert_subset_iff.mpr ⟨hgL,singleton_subset_iff.mpr hwL⟩
      have hh' := card_le_card hh
      rw [card_pair hgw] at hh'
      omega
  have hMe := hMeet e f he hf hn hEF.symm
  have hMf := hMeet f e hf he hn.symm hEF
  have hV : e ∪ f ⊆ W := union_subset (mem_powersetCard.mp (hb he)).1 (mem_powersetCard.mp (hb hf)).1
  have hVC : (e ∪ f).card ≤ 4 := by
    rw [card_union_of_disjoint hEF,(mem_powersetCard.mp (hb he)).2,(mem_powersetCard.mp (hb hf)).2]
  apply H (signedCost_supported_on_four hW hV hVC hr2 ?_ ?_ hRpos)
  · intro g hg
    have h2 := (mem_powersetCard.mp (hr hg)).2
    exact ⟨subset_of_meets_both h2 hEF (hMe.1 g hg) (hMf.1 g hg),h2⟩
  · intro g hg
    have h2 := (mem_powersetCard.mp (hb hg)).2
    refine ⟨?_,h2⟩
    by_cases hge : g = e
    · exact hge.symm ▸ subset_union_left
    by_cases hgf : g = f
    · exact hgf.symm ▸ subset_union_right
    exact subset_of_meets_both h2 hEF (hMe.2 g hg hge hgf) (hMf.2 g hg hgf hge)

/-- The exact (p,h,q)=(7,6,0) field, now without any formal premise beyond
the original Pack/Cut profile. -/
theorem Pack.zeroToPositive_of_p_seven_h_six (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 7) (hh : P.h c = 6) : P.B0Target := by
  have ht := P.tally c
  have hq : P.q c = 0 := by omega
  have ht2 : 3 * P.h c < P.p c * (2+1) := by omega
  obtain ⟨S,hS,hSc⟩ := P.exists_retainAAA_le_marks c ht2
  obtain ⟨hR,hB,hRB,hRc,hTot⟩ := P.markGraphs_spec c S
  have hR2 : (P.markRed c S).card ≤ 2 := by omega
  have h6 : (P.markRed c S).card + (P.markBlue c S).card = 6 := by omega
  obtain ⟨U,hU,hc⟩ := signedCost_sixEdges_le_two_red c.card_W hR hB hRB h6 hR2
  obtain ⟨hUW,hU4⟩ := mem_powersetCard.mp hU
  refine ⟨c.retainAndEnter S U (P.pureAAASubset c hS) hUW
    (P.card_each ⟨S,(mem_filter.mp hS).1⟩) hU4, ?_⟩
  rwa [P.r_of_signedGraph c S U hr hq hS hUW hU4]

#print axioms signedCost_sixEdges_le_two_red
#print axioms Pack.zeroToPositive_of_p_seven_h_six

end EFLF3.WeakCut
