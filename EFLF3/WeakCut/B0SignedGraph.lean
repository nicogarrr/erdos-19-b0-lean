module

public import EFLF3.WeakCut.B0SignedReduction

@[expose] public section

namespace EFLF3.WeakCut
open Finset

/-- Mark projection onto its two W vertices. -/
abbrev Cut.markPair (c : Cut) (e : Triple) : Finset Point := e ∩ c.W

private theorem Pack.markPair_card_B0 (P : Pack) (c : Cut) {e : Triple}
    (he : e ∈ P.byACard c 1) : (c.markPair e).card = 2 := by
  have h1 : (e ∩ c.A).card = 1 := (mem_filter.mp he).2
  have h3 : e.card = 3 := P.card_each ⟨e,(mem_filter.mp he).1⟩
  have ht := c.card_inter_A_add_W e
  change (e ∩ c.W).card = 2
  omega

private theorem Pack.markPair_inj_B0 (P : Pack) (c : Cut) :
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
  rw [P.markPair_card_B0 c he] at hc
  omega

/-- Signed simple graph of W marks: red if its anchor lies on S, blue otherwise. -/
def Pack.markRed (P : Pack) (c : Cut) (S : Finset Point) : Finset (Finset Point) :=
  (P.retainedMarks c S).image c.markPair

def Pack.markBlue (P : Pack) (c : Cut) (S : Finset Point) : Finset (Finset Point) :=
  ((P.byACard c 1).filter fun e => (e ∩ S).card ≠ 1).image c.markPair

def signedCost (R B : Finset (Finset Point)) (U : Finset Point) : ℕ :=
  (R.filter fun e => (e ∩ U).card = 1).card + (B.filter fun e => e ⊆ U).card

private theorem Pack.retainedMarks_sub_B0 (P : Pack) (c : Cut) (S : Finset Point) :
    P.retainedMarks c S ⊆ P.byACard c 1 := fun _ h => (mem_filter.mp h).1

/-- The projected signs are disjoint; counts and two-element edges are exact. -/
theorem Pack.markGraphs_spec (P : Pack) (c : Cut) (S : Finset Point) :
    P.markRed c S ⊆ c.W.powersetCard 2 ∧ P.markBlue c S ⊆ c.W.powersetCard 2 ∧
    Disjoint (P.markRed c S) (P.markBlue c S) ∧
    (P.markRed c S).card = (P.retainedMarks c S).card ∧
    (P.markRed c S).card + (P.markBlue c S).card = P.h c := by
  let R := P.retainedMarks c S
  let B := (P.byACard c 1).filter fun e => (e ∩ S).card ≠ 1
  have hr : R ⊆ P.byACard c 1 := P.retainedMarks_sub_B0 c S
  have hb : B ⊆ P.byACard c 1 := fun _ h => (mem_filter.mp h).1
  have hpair : ∀ e ∈ P.byACard c 1, c.markPair e ∈ c.W.powersetCard 2 :=
    fun _ h => mem_powersetCard.mpr ⟨inter_subset_right, P.markPair_card_B0 c h⟩
  have hd : Disjoint R B := by
    apply disjoint_left.mpr
    intro e he hf
    exact (mem_filter.mp hf).2 (mem_filter.mp he).2
  have hs : R ∪ B = P.byACard c 1 := by
    ext e
    simp [R,B,Pack.retainedMarks,← and_or_left,em]
  have hinj := P.markPair_inj_B0 c
  have hRc : (R.image c.markPair).card = R.card :=
    card_image_of_injOn fun _ hx _ hy => hinj (hr hx) (hr hy)
  have hBc : (B.image c.markPair).card = B.card :=
    card_image_of_injOn fun _ hx _ hy => hinj (hb hx) (hb hy)
  refine ⟨?_,?_,?_,hRc,?_⟩
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact hpair e (hr he)
  · intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact hpair e (hb he)
  · apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    obtain ⟨f,hf,hEq⟩ := mem_image.mp hy
    have H := hinj (hb hf) (hr he) hEq
    exact disjoint_left.mp hd he (H ▸ hf)
  · change (R.image c.markPair).card + (B.image c.markPair).card = P.h c
    rw [hRc,hBc,← card_union_of_disjoint hd, hs]

/-- With no old AAW or WWW, the new AAW count is precisely the signed-pair cost. -/
theorem Pack.r_of_signedGraph (P : Pack) (c : Cut) (S U : Finset Point)
    (hr : P.r c = 0) (hq : P.q c = 0) (hS : S ∈ P.byACard c 3)
    (hU : U ⊆ c.W) (h4 : U.card = 4) :
    P.r (c.retainAndEnter S U (P.pureAAASubset c hS) hU
      (P.card_each ⟨S,(mem_filter.mp hS).1⟩) h4) =
      signedCost (P.markRed c S) (P.markBlue c S) U := by
  rw [P.r_retainAAA_enterFour c S U hr hS hU h4]
  have hq0 := card_eq_zero.mp hq
  have h0 : P.retainWWW c U = ∅ := by simp [Pack.retainWWW,hq0]
  rw [h0,card_empty,Nat.zero_add]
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
      exact ⟨e,⟨he,by omega,by rw [← hcap, hE,P.markPair_card_B0 c he]⟩,rfl⟩
    · rintro ⟨e,⟨he,ha,hx⟩,rfl⟩
      have hc : (c.markPair e ∩ U).card = 2 := by rw [hcap,hx]
      have hE : c.markPair e ∩ U = c.markPair e :=
        eq_of_subset_of_card_le inter_subset_left (by rw [hc,P.markPair_card_B0 c he])
      exact ⟨⟨e,⟨he,by omega⟩,rfl⟩,inter_eq_left.mp hE⟩
  have hinj := P.markPair_inj_B0 c
  have hRc : (R.image c.markPair).card = R.card :=
    card_image_of_injOn fun _ hx _ hy => hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1
  have hBc : (B.image c.markPair).card = B.card :=
    card_image_of_injOn fun _ hx _ hy => hinj (mem_filter.mp hx).1 (mem_filter.mp hy).1
  rw [signedCost,hRed,hBlue,hRc,hBc]

#print axioms Pack.markGraphs_spec
#print axioms Pack.r_of_signedGraph

end EFLF3.WeakCut
