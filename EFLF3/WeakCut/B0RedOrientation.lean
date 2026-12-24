module

public import EFLF3.WeakCut.B0SixEdgeWitness

@[expose] public section
namespace EFLF3.WeakCut
open Finset

private theorem card_pick_incl {D : Finset Point} {x : Point} (hD : D.card = 6) (hx : x ∈ D) :
    ((D.powersetCard 3).filter fun K => x ∈ K).card = 10 := by
  have hEq : (D.powersetCard 3).filter (fun K => x ∈ K) =
      (D.powersetCard 3).filter fun K => ({x} : Finset Point) ⊆ K := by
    ext K
    simp
  rw [hEq,card_filter_powersetCard_subset ({x} : Finset Point) D 3 (by simp [hx]) (by simp),
    card_singleton,hD]
  decide

private theorem card_pick_excl {D : Finset Point} {x : Point} (hD : D.card = 6) (hx : x ∈ D) :
    ((D.powersetCard 3).filter fun K => x ∉ K).card = 10 := by
  have hEq : (D.powersetCard 3).filter (fun K => x ∉ K) = (D.erase x).powersetCard 3 := by
    ext K
    simp only [mem_filter,mem_powersetCard]
    constructor
    · rintro ⟨⟨hK,h3⟩,hn⟩
      refine ⟨fun z hz => mem_erase.mpr ⟨?_,hK hz⟩,h3⟩
      intro h
      exact hn (h ▸ hz)
    · rintro ⟨hK,h3⟩
      exact ⟨⟨fun _ hz => mem_of_mem_erase (hK hz),h3⟩,fun H => (mem_erase.mp (hK H)).1 rfl⟩
  rw [hEq,card_powersetCard,card_erase_of_mem hx,hD]
  decide

private theorem card_pick_full {D g : Finset Point} (hD : D.card = 6) (hg : g ⊆ D) (h2 : g.card = 2) :
    ((D.powersetCard 3).filter fun K => g ⊆ K).card = 4 := by
  rw [card_filter_powersetCard_subset g D 3 hg (by omega),hD,h2]
  decide

private theorem card_pick_cross {D g : Finset Point} (hD : D.card = 6) (hg : g ⊆ D) (h2 : g.card = 2) :
    ((D.powersetCard 3).filter fun K => (g ∩ K).card = 1).card = 12 := by
  obtain ⟨x,y,hxy,H⟩ := card_eq_two.mp h2
  have hx : x ∈ D := hg (H.symm ▸ mem_insert_self _ _)
  have hy : y ∈ D := hg (H.symm ▸ mem_insert_of_mem (mem_singleton_self _))
  let A := D.powersetCard 3
  let X := A.filter fun K => x ∈ K
  let Y := A.filter fun K => y ∈ K
  have hit : X ∩ Y = A.filter (fun K => g ⊆ K) := by
    ext K
    simp [X,Y,H,insert_subset_iff,and_assoc,and_left_comm]
  have hBoth : (X ∩ Y).card = 4 := by rw [hit,card_pick_full hD hg h2]
  have hX : X.card = 10 := card_pick_incl hD hx
  have hY : Y.card = 10 := card_pick_incl hD hy
  have hSum := card_union_add_card_inter X Y
  rw [hBoth,hX,hY] at hSum
  have hEq : A.filter (fun K => (g ∩ K).card = 1) = (X ∪ Y) \ (X ∩ Y) := by
    ext K
    simp only [A,X,Y,mem_sdiff,mem_union,mem_inter,mem_filter]
    refine ⟨?_,?_⟩
    · rintro ⟨hK,hI⟩
      have hm : (g ∩ K).Nonempty := card_pos.mp (by omega)
      obtain ⟨z,hz⟩ := hm
      have hz' := (mem_inter.mp hz).1
      rw [H] at hz'
      have hxyK : x ∈ K ∨ y ∈ K := by
        rcases mem_insert.mp hz' with rfl | hz'
        · exact Or.inl (mem_inter.mp hz).2
        · exact Or.inr ((mem_singleton.mp hz') ▸ (mem_inter.mp hz).2)
      refine ⟨hxyK.elim (fun h => Or.inl ⟨hK,h⟩) (fun h => Or.inr ⟨hK,h⟩),?_⟩
      rintro ⟨⟨_,hxK⟩,_,hyK⟩
      have heq : g ∩ K = g := inter_eq_left.mpr <| H ▸ insert_subset_iff.mpr ⟨hxK,singleton_subset_iff.mpr hyK⟩
      rw [heq,h2] at hI
      omega
    · rintro ⟨hK,hn⟩
      have hKA := hK.elim And.left And.left
      rcases hK with ⟨_,hxK⟩ | ⟨_,hyK⟩
      · have hh : y ∉ K := fun J => hn ⟨⟨hKA,hxK⟩,hKA,J⟩
        have heq : g ∩ K = {x} := by
          rw [H,insert_inter_of_mem hxK]
          simp [hh]
        exact ⟨hKA,by rw [heq,card_singleton]⟩
      · have hh : x ∉ K := fun J => hn ⟨⟨hKA,J⟩,hKA,hyK⟩
        have heq : g ∩ K = {y} := by
          rw [H,insert_inter_of_notMem hh,inter_eq_left.mpr (singleton_subset_iff.mpr hyK)]
        exact ⟨hKA,by rw [heq,card_singleton]⟩
  rw [hEq,card_sdiff_of_subset (inter_subset_left.trans subset_union_left),hBoth]
  omega

/-- Exact conditioned sums for the red-edge orientation used by the
analytic seven-mark argument. `x` is selected, `y` is excluded. -/
theorem signedCost_condition_red {W : Finset Point} {R B : Finset (Finset Point)} {x y : Point}
    (hW : W.card = 8) (hr : R ⊆ W.powersetCard 2) (hb : B ⊆ W.powersetCard 2)
    (hRB : Disjoint R B) (hxy : x ≠ y) (he : ({x,y} : Finset Point) ∈ R) :
    (∑ K ∈ (W \ {x,y}).powersetCard 3, signedCost R B (insert x K)) +
      2 * ((R.erase {x,y}).filter fun g => ¬ Disjoint g {x,y}).card +
      4 * (B.filter fun g => y ∈ g).card =
      20 + 12 * (R.card-1) + 4 * B.card + 6 * (B.filter fun g => x ∈ g).card := by
  classical
  let e : Finset Point := {x,y}
  let D := W \ e
  let N := D.powersetCard 3
  have hE := (mem_powersetCard.mp (hr he)).1
  have he2 : e.card = 2 := card_pair hxy
  have hD : D.card = 6 := by dsimp [D]; rw [card_sdiff_of_subset hE,hW,he2]
  have hN : N.card = 20 := by dsimp [N]; rw [card_powersetCard,hD]; decide
  have h_Dx (K : Finset Point) (hK : K ∈ N) : x ∉ K := fun J =>
    (mem_sdiff.mp ((mem_powersetCard.mp hK).1 J)).2 (mem_insert_self _ _)
  have h_Dy (K : Finset Point) (hK : K ∈ N) : y ∉ K := fun J =>
    (mem_sdiff.mp ((mem_powersetCard.mp hK).1 J)).2 (mem_insert_of_mem (mem_singleton_self _))
  let Cb (g : Finset Point) := (N.filter fun K => g ⊆ insert x K).card
  let Cr (g : Finset Point) := (N.filter fun K => (g ∩ insert x K).card = 1).card
  have hCr : Cr e = 20 := by
    have H : N.filter (fun K => (e ∩ insert x K).card = 1) = N := by
      apply filter_true_of_mem
      intro K hK
      have hEq : e ∩ insert x K = {x} := by
        ext z
        by_cases H : z = x
        · subst z; simp [e]
        · simp only [e,mem_inter,mem_insert,mem_singleton,H,false_or,iff_false]
          rintro ⟨rfl,J⟩
          exact h_Dy K hK J
      rw [hEq,card_singleton]
    dsimp [Cr]; rw [H,hN]
  have hShift (g : Finset Point) (hgW : g ⊆ W) (hg2 : g.card = 2) (hgE : g ≠ e) :
      (Cr g + 2 * (if ¬ Disjoint g e then (1 : ℕ) else 0) = 12) ∧
      (Cb g + 4 * (if y ∈ g then (1 : ℕ) else 0) = 4 + 6 * (if x ∈ g then (1 : ℕ) else 0)) := by
    have noBoth : ¬ (x ∈ g ∧ y ∈ g) := by
      rintro ⟨hx,hy⟩
      exact hgE ((eq_of_subset_of_card_le (insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩)
        (by rw [hg2,he2]) : e = g).symm)
    obtain ⟨u,v,huv,hgEq⟩ := card_eq_two.mp hg2
    have hSwap (u v : Point) (huv : u ≠ v) (hgEq : g = {u,v})
        (hOrder : u = x ∨ u = y ∨ (v ≠ x ∧ v ≠ y)) :
        (Cr g + 2 * (if ¬ Disjoint g e then (1 : ℕ) else 0) = 12) ∧
        (Cb g + 4 * (if y ∈ g then (1 : ℕ) else 0) = 4 + 6 * (if x ∈ g then (1 : ℕ) else 0)) := by
      have hu : u ∈ g := hgEq.symm ▸ mem_insert_self _ _
      have hv : v ∈ g := hgEq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      have hpu : u ∈ D ↔ u ≠ x ∧ u ≠ y := by
        simp [D,e,mem_sdiff,hgW hu]
      have hpv : v ∈ D ↔ v ≠ x ∧ v ≠ y := by
        simp [D,e,mem_sdiff,hgW hv]
      by_cases hux : u = x
      · subst u
        have hvy : v ≠ y := fun J => noBoth ⟨hu,J ▸ hv⟩
        have hvD := hpv.mpr ⟨huv.symm,hvy⟩
        have hyG : y ∉ g := fun J => noBoth ⟨hu,J⟩
        have hMeet : ¬ Disjoint g e := fun J => disjoint_left.mp J hu (mem_insert_self _ _)
        have hc : Cb g = 10 := by
          have H : N.filter (fun K => g ⊆ insert x K) = N.filter (fun K => v ∈ K) := by
            ext K
            simp [hgEq,insert_subset_iff,huv.symm]
          dsimp [Cb]; rw [H,card_pick_incl hD hvD]
        have hc' : Cr g = 10 := by
          have H : N.filter (fun K => (g ∩ insert x K).card = 1) = N.filter (fun K => v ∉ K) := by
            ext K
            simp only [mem_filter]
            refine and_congr_right fun _ => ?_
            rw [hgEq,insert_inter_of_mem (mem_insert_self _ _)]
            by_cases J : v ∈ K
            · simp [J,card_pair huv]
            · have Hv : ({v} : Finset Point) ∩ insert x K = ∅ := by
                ext z
                simp only [mem_inter,mem_singleton,mem_insert,notMem_empty,iff_false]
                rintro ⟨rfl,H'⟩
                exact J (H'.resolve_left huv.symm)
              simp [J,Hv]
          dsimp [Cr]; rw [H,card_pick_excl hD hvD]
        simp [hc,hc',hMeet,hu,hyG]
      · by_cases huy : u = y
        · subst u
          have hvx : v ≠ x := fun J => noBoth ⟨J ▸ hv,hu⟩
          have hvD := hpv.mpr ⟨hvx,huv.symm⟩
          have hxG : x ∉ g := fun J => noBoth ⟨J,hu⟩
          have hMeet : ¬ Disjoint g e := fun J => disjoint_left.mp J hu (mem_insert_of_mem (mem_singleton_self _))
          have hc : Cb g = 0 := by
            apply card_eq_zero.mpr
            apply eq_empty_iff_forall_notMem.mpr
            intro K hK
            obtain ⟨hKN,hsub⟩ := mem_filter.mp hK
            exact h_Dy K hKN ((mem_insert.mp (hsub hu)).resolve_left hxy.symm)
          have hc' : Cr g = 10 := by
            have H : N.filter (fun K => (g ∩ insert x K).card = 1) = N.filter (fun K => v ∈ K) := by
              ext K
              simp only [mem_filter]
              refine and_congr_right fun hK => ?_
              have hyK : y ∉ insert x K := by simp [hxy.symm,h_Dy K hK]
              rw [hgEq,insert_inter_of_notMem hyK]
              by_cases J : v ∈ K
              · simp [J]
              · have Hv : ({v} : Finset Point) ∩ insert x K = ∅ := by
                  ext z
                  simp only [mem_inter,mem_singleton,mem_insert,notMem_empty,iff_false]
                  rintro ⟨rfl,H'⟩
                  exact J (H'.resolve_left hvx)
                simp [J,Hv]
            dsimp [Cr]; rw [H,card_pick_incl hD hvD]
          simp [hc,hc',hMeet,hu,hxG]
        · by_cases hvx : v = x
          · exact False.elim ((hOrder.resolve_left hux |>.resolve_left huy).1 hvx)
          · by_cases hvy : v = y
            · exact False.elim ((hOrder.resolve_left hux |>.resolve_left huy).2 hvy)
            · have hGD : g ⊆ D := by
                rw [hgEq]
                exact insert_subset_iff.mpr ⟨hpu.mpr ⟨hux,huy⟩,singleton_subset_iff.mpr (hpv.mpr ⟨hvx,hvy⟩)⟩
              have hDis : Disjoint g e := disjoint_left.mpr fun z hz H => (mem_sdiff.mp (hGD hz)).2 H
              have hxG : x ∉ g := fun H => disjoint_left.mp hDis H (mem_insert_self _ _)
              have hyG : y ∉ g := fun H => disjoint_left.mp hDis H (mem_insert_of_mem (mem_singleton_self _))
              have hc : Cb g = 4 := by
                have H : N.filter (fun K => g ⊆ insert x K) = N.filter (fun K => g ⊆ K) := by
                  ext K
                  simp only [mem_filter]
                  exact and_congr_right fun _ => ⟨fun h z hz =>
                    (mem_insert.mp (h hz)).resolve_left (fun J => hxG (J ▸ hz)),fun h => h.trans (subset_insert _ _)⟩
                dsimp [Cb]; rw [H,card_pick_full hD hGD hg2]
              have hc' : Cr g = 12 := by
                have H (K : Finset Point) : g ∩ insert x K = g ∩ K := inter_insert_of_notMem hxG
                dsimp [Cr]; simp_rw [H]; exact card_pick_cross hD hGD hg2
              simp [hc,hc',hDis,hxG,hyG]
    -- Put an endpoint in {x,y}, when present, in first position for `hSwap`.
    by_cases Hx : u = x
    · exact hSwap u v huv hgEq (Or.inl Hx)
    by_cases Hy : u = y
    · exact hSwap u v huv hgEq (Or.inr (Or.inl Hy))
    by_cases Hx' : v = x
    · exact hSwap v u huv.symm (by rw [pair_comm]; exact hgEq) (Or.inl Hx')
    by_cases Hy' : v = y
    · exact hSwap v u huv.symm (by rw [pair_comm]; exact hgEq) (Or.inr (Or.inl Hy'))
    exact hSwap u v huv hgEq (Or.inr (Or.inr ⟨Hx',Hy'⟩))
  have hsB : ∑ K ∈ N, (B.filter fun g => g ⊆ insert x K).card = ∑ g ∈ B, Cb g := by
    simp only [Cb,card_eq_sum_ones,sum_filter]
    exact sum_comm
  have hsR : ∑ K ∈ N, (R.filter fun g => (g ∩ insert x K).card = 1).card = ∑ g ∈ R, Cr g := by
    simp only [Cr,card_eq_sum_ones,sum_filter]
    exact sum_comm
  have hsb : (∑ g ∈ B, Cb g) + 4 * (B.filter fun g => y ∈ g).card =
      4 * B.card + 6 * (B.filter fun g => x ∈ g).card := by
    calc
      _ = ∑ g ∈ B, (Cb g + 4 * (if y ∈ g then (1 : ℕ) else 0)) := by
        rw [sum_add_distrib,← mul_sum]
        congr 1
        rw [card_eq_sum_ones,sum_filter]
      _ = ∑ g ∈ B, (4 + 6 * (if x ∈ g then (1 : ℕ) else 0)) := by
        apply sum_congr rfl
        intro g hg
        have ⟨hgW,hg2⟩ := mem_powersetCard.mp (hb hg)
        exact (hShift g hgW hg2 (fun H => disjoint_left.mp hRB (show e ∈ R from he) (H ▸ hg))).2
      _ = _ := by
        rw [sum_add_distrib,← mul_sum,sum_const_nat (fun _ _ => rfl),Nat.mul_comm B.card]
        congr 1
        rw [card_eq_sum_ones,sum_filter]
  have hsr : (∑ g ∈ R.erase e, Cr g) + 2 * ((R.erase e).filter fun g => ¬ Disjoint g e).card =
      12 * (R.card-1) := by
    calc
      _ = ∑ g ∈ R.erase e, (Cr g + 2 * (if ¬ Disjoint g e then (1 : ℕ) else 0)) := by
        rw [sum_add_distrib,← mul_sum]
        congr 1
        rw [card_eq_sum_ones,sum_filter]
      _ = (R.erase e).card * 12 := by
        apply sum_const_nat
        intro g hg
        have ⟨hne,hm⟩ := mem_erase.mp hg
        have ⟨hgW,hg2⟩ := mem_powersetCard.mp (hr hm)
        exact (hShift g hgW hg2 hne).1
      _ = _ := by rw [card_erase_of_mem he,Nat.mul_comm]
  change (∑ K ∈ N, signedCost R B (insert x K)) +
    2 * ((R.erase e).filter fun g => ¬ Disjoint g e).card + _ = _
  simp only [signedCost,sum_add_distrib]
  have hse : (∑ g ∈ R.erase e, Cr g) + Cr e = ∑ g ∈ R, Cr g := sum_erase_add _ _ he
  rw [hsR,hsB,← hse,hCr]
  omega

#print axioms signedCost_condition_red


/-- A strict oriented sum gives a witness containing x and omitting y. -/
theorem signedCost_of_strict_red {W : Finset Point} {R B : Finset (Finset Point)} {x y : Point}
    (hW : W.card = 8) (hE : ({x,y} : Finset Point) ∈ W.powersetCard 2)
    (hxy : x ≠ y) (he : ({x,y} : Finset Point) ∈ R)
    (h : (∑ K ∈ (W \ {x,y}).powersetCard 3, signedCost R B (insert x K)) < 60) :
    ∃ U ∈ W.powersetCard 4, signedCost R B U = 1 ∨ signedCost R B U = 2 := by
  classical
  let N := (W \ {x,y}).powersetCard 3
  have ⟨hE',h2⟩ := mem_powersetCard.mp hE
  have hxW : x ∈ W := hE' (mem_insert_self _ _)
  have hD : (W \ {x,y}).card = 6 := by rw [card_sdiff_of_subset hE',hW,h2]
  have hN : N.card = 20 := by dsimp [N]; rw [card_powersetCard,hD]; decide
  by_contra H
  have hLo : ∀ K ∈ N, 3 ≤ signedCost R B (insert x K) := by
    intro K hK
    have ⟨hKD,hK3⟩ := mem_powersetCard.mp hK
    have hxK : x ∉ K := fun J => (mem_sdiff.mp (hKD J)).2 (mem_insert_self _ _)
    have hyK : y ∉ K := fun J => (mem_sdiff.mp (hKD J)).2 (mem_insert_of_mem (mem_singleton_self _))
    have hyI : y ∉ insert x K := by simp [hxy.symm,hyK]
    have hU : insert x K ∈ W.powersetCard 4 := mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨hxW,hKD.trans sdiff_subset⟩,by rw [card_insert_of_notMem hxK,hK3]⟩
    have hEq : ({x,y} : Finset Point) ∩ insert x K = {x} := by
      have h0 : ({y} : Finset Point) ∩ insert x K = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact hyI ((mem_singleton.mp (mem_inter.mp hz).1) ▸ (mem_inter.mp hz).2)
      rw [insert_inter_of_mem (mem_insert_self _ _),h0,insert_empty_eq]
    have hm : ({x,y} : Finset Point) ∈ R.filter fun g => (g ∩ insert x K).card = 1 :=
      mem_filter.mpr ⟨he,by rw [hEq,card_singleton]⟩
    have hp : 0 < (R.filter fun g => (g ∩ insert x K).card = 1).card := card_pos.mpr ⟨_,hm⟩
    have hpos : 0 < signedCost R B (insert x K) := by unfold signedCost; omega
    have H₁ : signedCost R B (insert x K) ≠ 1 := fun J => H ⟨_,hU,Or.inl J⟩
    have H₂ : signedCost R B (insert x K) ≠ 2 := fun J => H ⟨_,hU,Or.inr J⟩
    omega
  have hl := sum_le_sum hLo
  rw [sum_const_nat (fun _ _ => rfl),hN] at hl
  change (∑ K ∈ N, signedCost R B (insert x K)) < 60 at h
  omega

#print axioms signedCost_of_strict_red


/-- Seven distinct signed edges with one or two reds have a cost-one or cost-two four-set. -/
theorem signedCost_sevenEdges_one_or_two_red {W : Finset Point} {R B : Finset (Finset Point)}
    (hW : W.card = 8) (hr : R ⊆ W.powersetCard 2) (hb : B ⊆ W.powersetCard 2)
    (hRB : Disjoint R B) (hTotal : R.card + B.card = 7)
    (hRpos : 0 < R.card) (hRle : R.card ≤ 2) :
    ∃ U ∈ W.powersetCard 4, signedCost R B U = 1 ∨ signedCost R B U = 2 := by
  classical
  by_contra H
  obtain ⟨e,he⟩ := card_pos.mp hRpos
  have he₂ := (mem_powersetCard.mp (hr he)).2
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp he₂
  have he' : ({y,x} : Finset Point) ∈ R := by rwa [pair_comm]
  have h₁ := signedCost_condition_red hW hr hb hRB hxy he
  have h₂ := signedCost_condition_red hW hr hb hRB hxy.symm he'
  have h₃ : 60 ≤ ∑ K ∈ (W \ {x,y}).powersetCard 3, signedCost R B (insert x K) :=
    Nat.le_of_not_gt fun J => H (signedCost_of_strict_red hW (hr he) hxy he J)
  have h₄ : 60 ≤ ∑ K ∈ (W \ {y,x}).powersetCard 3, signedCost R B (insert y K) :=
    Nat.le_of_not_gt fun J => H (signedCost_of_strict_red hW (hr he') hxy.symm he' J)
  have hParts : (B.filter fun g => x ∈ g).card + (B.filter fun g => y ∈ g).card ≤ B.card := by
    have hNotBoth : Disjoint (B.filter fun g => x ∈ g) (B.filter fun g => y ∈ g) := by
      apply disjoint_left.mpr
      intro g hxg hyg
      have ⟨hg,hx⟩ := mem_filter.mp hxg
      have hy := (mem_filter.mp hyg).2
      have hSub : ({x,y} : Finset Point) ⊆ g := insert_subset_iff.mpr ⟨hx,singleton_subset_iff.mpr hy⟩
      have HE : ({x,y} : Finset Point) = g := eq_of_subset_of_card_le hSub (by
        rw [(mem_powersetCard.mp (hb hg)).2,card_pair hxy])
      exact disjoint_left.mp hRB he (HE ▸ hg)
    rw [← card_union_of_disjoint hNotBoth]
    exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  omega

#print axioms signedCost_sevenEdges_one_or_two_red

end EFLF3.WeakCut
