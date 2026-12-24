module

public import EFLF3.WeakCut.B0WWWParity

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- Exact contribution of a mark with a known anchor. -/
theorem Pack.mem_enteringMarks_of_anchor (P : Pack) (c : Cut) {S U e : Finset Point}
    (hS : S ∈ P.byACard c 3) (he : e ∈ P.byACard c 1) {a : Point} (ha : e ∩ c.A = {a}) :
    e ∈ P.enteringMarks c S U ↔
      (a ∈ S ∧ (e ∩ U).card = 1) ∨ (a ∉ S ∧ (e ∩ U).card = 2) := by
  have hSA := P.pureAAASubset c hS
  have hEq : e ∩ S = ({a} : Finset Point) ∩ S := by
    rw [← ha]
    ext x
    simp only [mem_inter]
    exact ⟨fun h => ⟨⟨h.1,hSA h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  simp only [Pack.enteringMarks,Pack.retainRed,Pack.retainBlue,mem_union,mem_filter,he,hEq,true_and]
  by_cases h : a ∈ S
  · rw [inter_eq_left.mpr (singleton_subset_iff.mpr h)]
    simp [h,card_singleton]
  · have hE : ({a} : Finset Point) ∩ S = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx =>
      h (mem_singleton.mp (mem_inter.mp hx).1 ▸ (mem_inter.mp hx).2)
    rw [hE]
    simp [h]

/-- The p=7, h=2 slice. The exceptional common-anchor case is eliminated
by pair linearity and the exterior-cost parity lemma. -/
theorem Pack.zeroToPositive_of_p_seven_h_two (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 7) (hh : P.h c = 2) : P.B0Target := by
  classical
  have ht := P.tally c
  have hq : P.q c = 4 := by omega
  let Q := P.byACard c 0
  let M := P.byACard c 1
  have hMc : M.card = 2 := hh
  by_contra hFail
  have hNoOne (T : Triple) (hT : T ∈ Q) (x : Point) (hx : x ∈ c.W) (hxt : x ∉ T) :
      (P.retainWWW c (insert x T)).card ≠ 1 := by
    intro H
    obtain ⟨hU,h4⟩ := P.enterFour_of_WWW_insert c hT hx hxt
    obtain ⟨S,hS,hB⟩ := P.exists_retainAAA_markCost_le c hp (insert x T)
    exact hFail (P.zeroToPositive_of_enteringCost c hr hS hU h4 (by omega) (by omega))
  have h02 (T : Triple) (hT : T ∈ Q) (x : Point) (hx : x ∈ c.W) (hxt : x ∉ T) :
      (P.retainWWW c (insert x T)).card = 0 ∨ (P.retainWWW c (insert x T)).card = 2 :=
    P.WWW_insert_cost_zero_or_two_of_no_one c hq hT (hNoOne _ hT) x hx hxt
  have hTwo (T V : Triple) (hT : T ∈ Q) (hV : V ∈ Q) (hI : (V ∩ T).card = 1)
      (x : Point) (hxV : x ∈ V) (hxt : x ∉ T) : (P.retainWWW c (insert x T)).card = 2 := by
    have hxW := P.WWW_subset_W c hV hxV
    have hxF : V ∈ P.retainWWW c (insert x T) := by
      rw [P.retainWWW_insert_WWW c hT hxt]
      exact mem_filter.mpr ⟨hV,hxV,hI⟩
    have hPos := card_pos.mpr ⟨V,hxF⟩
    rcases h02 T hT x hxW hxt with h | h <;> omega
  obtain ⟨e,f,hef,hM⟩ := card_eq_two.mp hMc
  have he : e ∈ M := by simp [hM]
  have hf : f ∈ M := by simp [hM]
  obtain ⟨a,ha⟩ := card_eq_one.mp (mem_filter.mp he).2
  obtain ⟨b,hb⟩ := card_eq_one.mp (mem_filter.mp hf).2
  have hAB : a = b := by
    by_contra hne
    obtain ⟨T,hT,x,hx,hxt,hW⟩ := P.exists_WWW_insert_cost_one_or_two c (by omega) (by omega)
    have h2 : (P.retainWWW c (insert x T)).card = 2 := hW.resolve_left (hNoOne T hT x hx hxt)
    obtain ⟨hU,h4⟩ := P.enterFour_of_WWW_insert c hT hx hxt
    obtain ⟨S,hS,heN,hfN⟩ := P.neutral_two_of_compatible c hp he hf ha hb (fun H => False.elim (hne H))
    have h0 : (P.enteringMarks c S (insert x T)).card = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      have h := P.enteringMarks_subset c S (insert x T) hz
      rw [show P.byACard c 1 = M from rfl,hM] at h
      simp only [mem_insert,mem_singleton] at h
      rcases h with rfl | rfl
      · exact heN hz
      · exact hfN hz
    exact hFail (P.zeroToPositive_of_enteringCost c hr hS hU h4 (by omega) (by omega))
  subst b
  have haA : a ∈ c.A := (mem_inter.mp (ha.symm ▸ mem_singleton_self a)).2
  have hNE : ∀ T ∈ Q, e ≠ T := by
    intro T hT H
    have h₀ : (T ∩ c.A).card = 0 := (mem_filter.mp hT).2
    have h₁ : (e ∩ c.A).card = 1 := (mem_filter.mp he).2
    rw [H] at h₁
    omega
  have hNF : ∀ T ∈ Q, f ≠ T := by
    intro T hT H
    have h₀ : (T ∩ c.A).card = 0 := (mem_filter.mp hT).2
    have h₁ : (f ∩ c.A).card = 1 := (mem_filter.mp hf).2
    rw [H] at h₁
    omega
  have hOneE (T : Triple) (hT : T ∈ Q) : (e ∩ T).card ≤ 1 := P.card_inter_le_one_of_byACard c he hT (hNE T hT)
  have hOneF (T : Triple) (hT : T ∈ Q) : (f ∩ T).card ≤ 1 := P.card_inter_le_one_of_byACard c hf hT (hNF T hT)
  have hAww (U : Finset Point) (hU : U ⊆ c.W) (h4 : U.card = 4)
      (h2 : (P.retainWWW c U).card = 2) :
      (e ∩ U).card = 2 ∨ (f ∩ U).card = 2 := by
    have fromS (S : Triple) (hS : S ∈ P.byACard c 3) : e ∈ P.enteringMarks c S U ∨ f ∈ P.enteringMarks c S U := by
      have hPos : 0 < (P.enteringMarks c S U).card := by
        by_contra! hZ
        exact hFail (P.zeroToPositive_of_enteringCost c hr hS hU h4 (by omega) (by omega))
      obtain ⟨z,hz⟩ := card_pos.mp hPos
      have hzM : z ∈ M := P.enteringMarks_subset c S U hz
      simp only [hM,mem_insert,mem_singleton] at hzM
      rcases hzM with rfl | rfl
      · exact Or.inl hz
      · exact Or.inr hz
    obtain ⟨L,hL,hLbit⟩ := P.prescribe_AAA_point_of_p_seven c hp haA false
    have hNL : a ∉ L := fun H => Bool.false_ne_true (hLbit.mp H)
    have hl := fromS L hL
    rw [P.mem_enteringMarks_of_anchor c hL he ha,P.mem_enteringMarks_of_anchor c hL hf hb] at hl
    simpa [hNL] using hl
  have hInsert (g T : Triple) (x : Point) (hxt : x ∉ T) :
      (g ∩ insert x T).card = (g ∩ T).card + if x ∈ g then 1 else 0 := by
    by_cases hx : x ∈ g
    · have hEq : g ∩ insert x T = insert x (g ∩ T) := by
        ext y
        by_cases hy : y = x
        · subst y; simp [hx]
        · simp [hy]
      rw [hEq,card_insert_of_notMem (fun H => hxt (mem_inter.mp H).2)]
      simp [hx]
    · have hEq : g ∩ insert x T = g ∩ T := by
        ext y
        by_cases hy : y = x
        · subst y; simp [hx]
        · simp [hy]
      simp [hEq,hx]
  have hForced (T : Triple) (hT : T ∈ Q) (x : Point) (hx : x ∈ c.W) (hxt : x ∉ T)
      (h2 : (P.retainWWW c (insert x T)).card = 2) : x ∈ e ∪ f := by
    obtain ⟨hU,h4⟩ := P.enterFour_of_WWW_insert c hT hx hxt
    have h₂ := hAww (insert x T) hU h4 h2
    rw [hInsert e T x hxt,hInsert f T x hxt] at h₂
    have hE := hOneE T hT
    have hF := hOneF T hT
    by_contra H
    have hxe : x ∉ e := fun h => H (mem_union_left _ h)
    have hxf : x ∉ f := fun h => H (mem_union_right _ h)
    simp [hxe,hxf] at h₂
    omega
  have hMeeting (T V : Triple) (hT : T ∈ Q) (hV : V ∈ Q) (hI : (V ∩ T).card = 1)
      (x : Point) (hxV : x ∈ V) (hxt : x ∉ T) : x ∈ e ∪ f :=
    hForced T hT x (P.WWW_subset_W c hV hxV) hxt (hTwo T V hT hV hI x hxV hxt)
  have hIntersectUnmarked (T V : Triple) (hT : T ∈ Q) (hV : V ∈ Q) (hI : (V ∩ T).card = 1)
      (z : Point) (hzV : z ∈ V) (hzT : z ∈ T) : z ∉ e ∪ f := by
    have hLoc : (V ∩ (e ∪ f)).card ≤ 2 := by
      rw [inter_union_distrib_left]
      have hc := card_union_le (V ∩ e) (V ∩ f)
      rw [inter_comm V e,inter_comm V f] at hc
      rw [inter_comm V e,inter_comm V f]
      have h₁ := hOneE V hV
      have h₂ := hOneF V hV
      omega
    have h3 : V.card = 3 := P.card_each ⟨V,(mem_filter.mp hV).1⟩
    have hNoSub : ¬ V ⊆ e ∪ f := fun H => by
      have h := inter_eq_left.mpr H
      rw [h] at hLoc
      omega
    obtain ⟨y,hy⟩ := sdiff_nonempty.mpr hNoSub
    obtain ⟨hyV,hyM⟩ := mem_sdiff.mp hy
    have hyT : y ∈ T := by
      by_contra H
      exact hyM (hMeeting T V hT hV hI y hyV H)
    have hEq : V ∩ T = {y} := eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_inter.mpr ⟨hyV,hyT⟩)) (by rw [hI,card_singleton]) |>.symm
    exact (mem_singleton.mp (hEq ▸ mem_inter.mpr ⟨hzV,hzT⟩)) ▸ hyM
  obtain ⟨T,hT,V,hV,_,hI⟩ := P.exists_WWW_meet c (by omega)
  have h3 (Z : Triple) (hZ : Z ∈ Q) : Z.card = 3 := P.card_each ⟨Z,(mem_filter.mp hZ).1⟩
  have hVT : ¬ V ⊆ T := by
    intro H
    have h := hI
    rw [inter_eq_left.mpr H,h3 V hV] at h
    exact (by decide : (3 : ℕ) ≠ 1) h
  obtain ⟨u,hu⟩ := sdiff_nonempty.mpr hVT
  obtain ⟨huV,huT⟩ := mem_sdiff.mp hu
  have h2 := hTwo T V hT hV hI u huV huT
  let F := P.retainWWW c (insert u T)
  have hF : F.card = 2 := h2
  have hF' : F = Q.filter (fun Z => u ∈ Z ∧ (Z ∩ T).card = 1) :=
    P.retainWWW_insert_WWW c hT huT
  have hVm : V ∈ F := hF'.symm ▸ mem_filter.mpr ⟨hV,huV,hI⟩
  have hOne : (F.erase V).card = 1 := by rw [card_erase_of_mem hVm,hF]
  obtain ⟨Z,hZ⟩ := card_pos.mp (show 0 < (F.erase V).card by omega)
  obtain ⟨hZV,hZF⟩ := mem_erase.mp hZ
  obtain ⟨hZQ,huZ,_⟩ := mem_filter.mp (hF' ▸ hZF)
  have hZVI : (Z ∩ V).card = 1 := by
    have hlo : 0 < (Z ∩ V).card := card_pos.mpr ⟨u,mem_inter.mpr ⟨huZ,huV⟩⟩
    have hhi := P.card_inter_le_one_of_byACard c hZQ hV hZV
    omega
  exact hIntersectUnmarked V Z hV hZQ hZVI u huZ huV (hMeeting T V hT hV hI u huV huT)

/-- The full pSevenLowH field in the B0 bridge partition. -/
theorem Pack.zeroToPositive_of_p_seven_h_le_three (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 7) (hh : P.h c ≤ 3) : P.B0Target := by
  by_cases h₁ : P.h c ≤ 1
  · exact P.zeroToPositive_of_p_seven_h_le_one c hr hp h₁
  by_cases h₂ : P.h c = 2
  · exact P.zeroToPositive_of_p_seven_h_two c hr hp h₂
  · exact P.zeroToPositive_of_p_seven_h_three c hr hp (by omega)

#print axioms Pack.zeroToPositive_of_p_seven_h_two
#print axioms Pack.zeroToPositive_of_p_seven_h_le_three

end EFLF3.WeakCut
