module
public import EFLF3.WeakCut.B0SignedGraph

@[expose] public section
namespace EFLF3.WeakCut
open Finset

private theorem Pack.markPair_card_WWW (P : Pack) (c : Cut) {e : Triple}
    (he : e ∈ P.byACard c 1) : (c.markPair e).card = 2 := by
  have h1 : (e ∩ c.A).card = 1 := (mem_filter.mp he).2
  have h3 : e.card = 3 := P.card_each ⟨e,(mem_filter.mp he).1⟩
  have ht := c.card_inter_A_add_W e
  change (e ∩ c.W).card = 2
  omega

private theorem Pack.markPair_inj_WWW (P : Pack) (c : Cut) :
    Set.InjOn c.markPair (↑(P.byACard c 1) : Set Triple) := by
  intro e he f hf hEq
  change e ∈ P.byACard c 1 at he
  change f ∈ P.byACard c 1 at hf
  by_contra hne
  have hl := P.linear ⟨e,(mem_filter.mp he).1⟩ ⟨f,(mem_filter.mp hf).1⟩ (by simpa using hne)
  change (e ∩ f).card ≤ 1 at hl
  have hs : c.markPair e ⊆ e ∩ f := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_inter.mp (hEq ▸ hx)).1⟩
  have hc := card_le_card hs
  rw [P.markPair_card_WWW c he] at hc
  omega

/-- Exact signed-graph cost, including the old WWW triples that become AAW. -/
theorem Pack.r_of_signedGraph_with_WWW (P : Pack) (c : Cut) (S U : Finset Point)
    (hr : P.r c = 0) (hS : S ∈ P.byACard c 3)
    (hU : U ⊆ c.W) (h4 : U.card = 4) :
    P.r (c.retainAndEnter S U (P.pureAAASubset c hS) hU
      (P.card_each ⟨S,(mem_filter.mp hS).1⟩) h4) =
      (P.retainWWW c U).card + signedCost (P.markRed c S) (P.markBlue c S) U := by
  rw [P.r_retainAAA_enterFour c S U hr hS hU h4]
  let R := P.retainRed c S U
  let B := P.retainBlue c S U
  have hcap (e : Triple) : c.markPair e ∩ U = e ∩ U := by
    ext x
    simp only [Cut.markPair,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hU h.2⟩,h.2⟩⟩
  have hRed : (P.markRed c S).filter (fun e => (e ∩ U).card = 1) = R.image c.markPair := by
    ext x
    simp only [Pack.markRed, R, Pack.retainRed, Pack.retainedMarks, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨e,⟨he,ha⟩,rfl⟩,hx⟩
      rw [hcap e] at hx
      exact ⟨e,⟨he,ha,hx⟩,rfl⟩
    · rintro ⟨e,⟨he,ha,hx⟩,rfl⟩
      exact ⟨⟨e,⟨he,ha⟩,rfl⟩,(hcap e).symm ▸ hx⟩
  have hBlue : (P.markBlue c S).filter (fun e => e ⊆ U) = B.image c.markPair := by
    ext x
    simp only [Pack.markBlue, B, Pack.retainBlue, mem_filter, mem_image]
    have hSA := P.pureAAASubset c hS
    have hbound (e : Triple) (he : e ∈ P.byACard c 1) : (e ∩ S).card ≤ 1 := by
      have hA : (e ∩ c.A).card = 1 := (mem_filter.mp he).2
      rw [← hA]
      exact card_le_card fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,hSA (mem_inter.mp hx).2⟩
    constructor
    · rintro ⟨⟨e,⟨he,ha⟩,rfl⟩,hx⟩
      have h1 := hbound e he
      have hE : c.markPair e ∩ U = c.markPair e := inter_eq_left.mpr hx
      exact ⟨e,⟨he,by omega,by rw [← hcap, hE,P.markPair_card_WWW c he]⟩,rfl⟩
    · rintro ⟨e,⟨he,ha,hx⟩,rfl⟩
      have hc : (c.markPair e ∩ U).card = 2 := by rw [hcap,hx]
      have hE : c.markPair e ∩ U = c.markPair e :=
        eq_of_subset_of_card_le inter_subset_left (by rw [hc,P.markPair_card_WWW c he])
      exact ⟨⟨e,⟨he,by omega⟩,rfl⟩,inter_eq_left.mp hE⟩
  have hinj := P.markPair_inj_WWW c
  have hRc : (R.image c.markPair).card = R.card :=
    card_image_of_injOn fun _ hx _ hy => hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1
  have hBc : (B.image c.markPair).card = B.card :=
    card_image_of_injOn fun _ hx _ hy => hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1
  rw [signedCost,hRed,hBlue,hRc,hBc,Nat.add_assoc]

#print axioms Pack.r_of_signedGraph_with_WWW


/-- The only old WWW line gives an indicator of exactly two selected vertices. -/
theorem Pack.exists_uniqueWWW (P : Pack) (c : Cut) (hq : P.q c = 1) :
    ∃ T ∈ P.byACard c 0, T ⊆ c.W ∧ T.card = 3 ∧
      ∀ U, (P.retainWWW c U).card = if (T ∩ U).card = 2 then 1 else 0 := by
  classical
  have hcard : (P.byACard c 0).card = 1 := hq
  obtain ⟨T,hT⟩ := card_eq_one.mp hcard
  have hm : T ∈ P.byACard c 0 := hT.symm ▸ mem_singleton_self T
  have ⟨htp,ht0⟩ := mem_filter.mp hm
  have h0 : (T ∩ c.A).card = 0 := ht0
  have hInt := card_eq_zero.mp h0
  have hTW : T ⊆ c.W := by
    intro x hx
    refine mem_sdiff.mpr ⟨mem_univ _,fun H => ?_⟩
    exact notMem_empty _ (hInt ▸ mem_inter.mpr ⟨hx,H⟩)
  refine ⟨T,hm,hTW,P.card_each ⟨T,htp⟩,fun U => ?_⟩
  rw [Pack.retainWWW,hT]
  by_cases H : (T ∩ U).card = 2 <;> simp [H,filter_singleton]

/-- No projected W pair of an old mark can lie inside any old WWW line. -/
theorem Pack.markPair_not_subset_WWW (P : Pack) (c : Cut) {e T : Triple}
    (he : e ∈ P.byACard c 1) (hT : T ∈ P.byACard c 0) : ¬ c.markPair e ⊆ T := by
  intro hc
  have hpair := P.markPair_card_WWW c he
  change (e ∩ c.W).card = 2 at hpair
  have h : e = T := P.owner_unique (mem_filter.mp he).1 (mem_filter.mp hT).1
    (by omega) inter_subset_left hc
  have h1 : (e ∩ c.A).card = 1 := (mem_filter.mp he).2
  have h0 : (T ∩ c.A).card = 0 := (mem_filter.mp hT).2
  rw [h] at h1
  omega

/-- In the one-WWW case the projected marks avoid all pairs of its triple. -/
theorem Pack.markGraphs_avoidWWW (P : Pack) (c : Cut) (S : Finset Point) {T : Triple}
    (hT : T ∈ P.byACard c 0) : ∀ g ∈ P.markRed c S ∪ P.markBlue c S, ¬ g ⊆ T := by
  classical
  intro g hg
  rcases mem_union.mp hg with H | H
  · obtain ⟨e,he,rfl⟩ := mem_image.mp H
    exact P.markPair_not_subset_WWW c (mem_filter.mp he).1 hT
  · obtain ⟨e,he,rfl⟩ := mem_image.mp H
    exact P.markPair_not_subset_WWW c (mem_filter.mp he).1 hT

#print axioms Pack.exists_uniqueWWW
#print axioms Pack.markGraphs_avoidWWW

end EFLF3.WeakCut
