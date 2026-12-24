module
public import EFLF3.WeakCut.B0LowPHighH

@[expose] public section
open Finset
namespace EFLF3.WeakCut
namespace B0HFour

/- The geometric input is the h=4 argument in the private B0 note; the
p=5 exception below uses the same two-point exchange as the p=4 case. -/
private theorem localDegree_bound (P : Pack) (F : Finset Triple) (S : Finset Point)
    (hF : F ⊆ P.triples) (hS : ∀ e ∈ F, e ⊆ S) {a : Point} (ha : a ∈ S) :
    2 * (F.filter (a ∈ ·)).card + 1 ≤ S.card := by
  let G := F.filter (a ∈ ·)
  let f (e : Triple) := e.erase a
  have hd : (↑G : Set Triple).PairwiseDisjoint f := by
    intro e he g hg hne
    change e ∈ G at he
    change g ∈ G at hg
    rcases mem_filter.mp he with ⟨heF, hea⟩
    rcases mem_filter.mp hg with ⟨hgF, hga⟩
    apply Finset.disjoint_left.mpr
    intro x hx hxx
    have hxa : x ≠ a := (mem_erase.mp hx).1
    have hsub : ({x,a} : Finset Point) ⊆ e ∩ g := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_inter.mpr ⟨mem_of_mem_erase hx, mem_of_mem_erase hxx⟩
      · exact mem_inter.mpr ⟨hea,hga⟩
    have hu := card_le_card hsub
    rw [card_pair hxa] at hu
    have hl := P.linear ⟨e, hF heF⟩ ⟨g, hF hgF⟩ (by simpa using hne)
    change (e ∩ g).card ≤ 1 at hl
    omega
  have hw (e : Triple) (he : e ∈ G) : (f e).card = 2 := by
    have h3 : e.card = 3 := P.card_each ⟨e, hF (mem_filter.mp he).1⟩
    exact (card_erase_of_mem (mem_filter.mp he).2).trans (by rw [h3])
  have hs : G.biUnion f ⊆ S.erase a := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_biUnion.mp hx
    exact mem_erase.mpr ⟨(mem_erase.mp hxe).1, hS e (mem_filter.mp he).1 (mem_of_mem_erase hxe)⟩
  have hb := card_le_card hs
  rw [card_biUnion hd, sum_const_nat hw, card_erase_of_mem ha] at hb
  change G.card * 2 ≤ S.card - 1 at hb
  have hp := card_pos.mpr ⟨a,ha⟩
  change 2 * G.card + 1 ≤ S.card
  omega

private theorem localDegree_sum (P : Pack) (F : Finset Triple) (S : Finset Point)
    (hF : F ⊆ P.triples) (hS : ∀ e ∈ F, e ⊆ S) :
    ∑ a ∈ S, (F.filter (a ∈ ·)).card = F.card * 3 := by
  calc
    ∑ a ∈ S, (F.filter (a ∈ ·)).card =
        ∑ a ∈ S, ∑ e ∈ F, if a ∈ e then (1 : ℕ) else 0 := by
          apply sum_congr rfl
          intro a _
          rw [card_eq_sum_ones, sum_filter]
    _ = ∑ e ∈ F, ∑ a ∈ S, if a ∈ e then (1 : ℕ) else 0 := sum_comm
    _ = F.card * 3 := by
      apply sum_const_nat
      intro e he
      have hEq : S.filter (· ∈ e) = e := by
        ext a
        simp only [mem_filter]
        exact ⟨And.right, fun h => ⟨hS e he h, h⟩⟩
      rw [← sum_filter, hEq, ← card_eq_sum_ones]
      exact P.card_each ⟨e,hF he⟩

private theorem q_le_eight (P : Pack) (c : Cut) : P.q c ≤ 8 := by
  let F := P.byACard c 0
  have hF : F ⊆ P.triples := fun _ he => (mem_filter.mp he).1
  have heW (e : Triple) (he : e ∈ F) : e ⊆ c.W := by
    have h0 : (e ∩ c.A).card = 0 := (mem_filter.mp he).2
    have hz := card_eq_zero.mp h0
    intro x hx
    rw [Cut.W]
    refine mem_sdiff.mpr ⟨mem_univ _,fun ha => ?_⟩
    have hm := mem_inter.mpr ⟨hx,ha⟩
    rw [hz] at hm
    exact notMem_empty _ hm
  have hdeg (a : Point) (ha : a ∈ c.W) : (F.filter (a ∈ ·)).card ≤ 3 := by
    have hb := localDegree_bound P F c.W hF heW ha
    rw [c.card_W] at hb
    omega
  have ht := localDegree_sum P F c.W hF heW
  have hb : ∑ a ∈ c.W, (F.filter (a ∈ ·)).card ≤ ∑ _a ∈ c.W, (3 : ℕ) := sum_le_sum hdeg
  rw [sum_const_nat (fun _ _ => rfl), c.card_W, ht] at hb
  change F.card ≤ 8
  omega

private theorem old_not_two (P : Pack) (c : Cut) (hr : P.r c = 0)
    {e : Triple} (he : e ∈ P.triples) : (e ∩ c.A).card ≠ 2 := by
  intro h
  have hm : e ∈ P.byACard c 2 := mem_filter.mpr ⟨he,h⟩
  have hb : P.byACard c 2 = ∅ := by
    apply card_eq_zero.mp
    rw [← P.aaw_eq_byACard c]
    exact hr
  simp [hb] at hm

private theorem column_sum (P : Pack) (c : Cut) :
    ∑ w ∈ c.W, (P.b0Column c w).card = P.h c * 2 := by
  let F := P.byACard c 1
  calc
    ∑ w ∈ c.W, (P.b0Column c w).card =
        ∑ w ∈ c.W, ∑ e ∈ F, if w ∈ e then (1 : ℕ) else 0 := by
          apply sum_congr rfl
          intro w _
          unfold Pack.b0Column
          rw [card_eq_sum_ones,sum_filter]
    _ = ∑ e ∈ F, ∑ w ∈ c.W, if w ∈ e then (1 : ℕ) else 0 := sum_comm
    _ = P.h c * 2 := by
      change _ = F.card * 2
      apply sum_const_nat
      intro e he
      rw [← sum_filter, ← card_eq_sum_ones,filter_mem_eq_inter,inter_comm]
      have hc : e.card = 3 := P.card_each ⟨e,(mem_filter.mp he).1⟩
      have ha : (e ∩ c.A).card = 1 := (mem_filter.mp he).2
      have hs := c.card_inter_A_add_W e
      omega

private theorem pure_sum (P : Pack) (c : Cut) :
    ∑ a ∈ c.A, P.pureARow c a = P.p c * 3 :=
  localDegree_sum P _ _ (fun _ he => (mem_filter.mp he).1)
    (fun _ he => P.pureAAASubset c he)

private theorem positive_at_full (P : Pack) (c : Cut) {x a : Point}
    (ha : a ∈ c.A) (h3 : P.pureARow c x = 3) :
    0 < P.pureARow c a := by
  let F := P.byACard c 3
  let S := F.biUnion id
  have heS (e : Triple) (he : e ∈ F) : e ⊆ S := fun z hz => mem_biUnion.mpr ⟨e,he,hz⟩
  have hSA : S ⊆ c.A := by
    intro z hz
    obtain ⟨e,he,hze⟩ := mem_biUnion.mp hz
    exact P.pureAAASubset c he hze
  have hxs : x ∈ S := by
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (F.filter (x ∈ ·)).card by
      change 0 < P.pureARow c x; omega)
    exact mem_biUnion.mpr ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2⟩
  have hb := localDegree_bound P F S (fun _ he => (mem_filter.mp he).1) heS hxs
  change 2 * P.pureARow c x + 1 ≤ S.card at hb
  have heq : S = c.A := eq_of_subset_of_card_le hSA (by rw [c.card_A]; omega)
  obtain ⟨e,he,hae⟩ := mem_biUnion.mp (show a ∈ S from heq.symm ▸ ha)
  exact card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hae⟩⟩

private theorem at_most_three (P : Pack) (c : Cut) {a : Point} (ha : a ∈ c.A) :
    P.pureARow c a ≤ 3 := by
  have hb := localDegree_bound P (P.byACard c 3) c.A (fun _ he => (mem_filter.mp he).1)
    (fun _ he => P.pureAAASubset c he) ha
  change 2 * P.pureARow c a + 1 ≤ c.A.card at hb
  rw [c.card_A] at hb
  omega

private theorem mark_form (P : Pack) (c : Cut) {e : Triple} (he : e ∈ P.byACard c 1) :
    ∃ a ∈ c.A, ∃ u ∉ c.A, ∃ v ∉ c.A, u ≠ v ∧ e = {a,u,v} := by
  have hA := Finset.card_eq_one.mp (mem_filter.mp he).2
  obtain ⟨a,hA⟩ := hA
  have ha : a ∈ e ∩ c.A := by rw [hA]; simp
  have e3 : e.card = 3 := P.card_each ⟨e,(mem_filter.mp he).1⟩
  have h2 : (e.erase a).card = 2 := by rw [card_erase_of_mem (mem_inter.mp ha).1,e3]
  obtain ⟨u,v,huv,hUV⟩ := card_eq_two.mp h2
  have hW (x : Point) (hx : x ∈ e.erase a) : x ∉ c.A := by
    intro hxa
    have hxx := mem_inter.mpr ⟨mem_of_mem_erase hx,hxa⟩
    rw [hA,mem_singleton] at hxx
    exact (mem_erase.mp hx).1 hxx
  refine ⟨a,(mem_inter.mp ha).2,u,hW u (by rw [hUV]; simp),v,hW v (by rw [hUV]; simp),huv,?_⟩
  rw [← hUV,insert_erase (mem_inter.mp ha).1]

private theorem column_one (P : Pack) (c : Cut) (hh : P.h c = 4)
    (hpos : ∀ w ∈ c.W, (P.b0Column c w).card ≠ 0) :
    ∀ w ∈ c.W, (P.b0Column c w).card = 1 := by
  intro w hw
  have H : ((P.b0Column c w).card + ∑ z ∈ c.W.erase w, (P.b0Column c z).card) = 8 := by
    rw [add_comm,sum_erase_add _ _ hw,column_sum P c,hh]
  have H' : (∑ _z ∈ c.W.erase w, (1 : ℕ)) ≤ ∑ z ∈ c.W.erase w, (P.b0Column c z).card :=
    sum_le_sum (fun z hz => Nat.one_le_iff_ne_zero.mpr (hpos z (mem_of_mem_erase hz)))
  rw [sum_const_nat (fun _ _ => rfl),card_erase_of_mem hw,c.card_W] at H'
  exact Nat.le_antisymm (by omega) (Nat.one_le_iff_ne_zero.mpr (hpos w hw))

private theorem column_eq (P : Pack) (c : Cut) {w : Point} {e : Triple}
    (hc : (P.b0Column c w).card = 1) (he : e ∈ P.byACard c 1) (hw : w ∈ e) :
    P.b0Column c w = {e} :=
  by
  apply (eq_of_subset_of_card_le (s := {e}) (t := P.b0Column c w) ?_ ?_).symm
  · exact singleton_subset_iff.mpr (mem_filter.mpr ⟨he,hw⟩)
  · rw [hc,card_singleton]


private theorem pair_subset {a b : Point} {s : Finset Point} (ha : a ∈ s) (hb : b ∈ s) :
    ({a,b} : Finset Point) ⊆ s := insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hb⟩

private def doubleExchange (c : Cut) {a b u v : Point} (ha : a ∈ c.A) (hb : b ∈ c.A)
    (hab : a ≠ b) (hu : u ∉ c.A) (hv : v ∉ c.A) (huv : u ≠ v) : Cut :=
  ⟨(c.A \ {a,b}) ∪ {u,v}, by
    have hd : Disjoint (c.A \ {a,b}) ({u,v} : Finset Point) := by
      apply disjoint_left.mpr
      intro z hz he
      rcases (show z = u ∨ z = v by simpa using he) with rfl | rfl
      · exact hu (mem_sdiff.mp hz).1
      · exact hv (mem_sdiff.mp hz).1
    have hsub : ({a,b} : Finset Point) ⊆ c.A := pair_subset ha hb
    rw [card_union_of_disjoint hd, card_sdiff_of_subset hsub,card_pair hab,card_pair huv,c.card_A]⟩

private theorem pair_inter_card (e : Triple) {a b : Point} (hab : a ≠ b) :
    (e ∩ {a,b}).card = (if a ∈ e then 1 else 0) + (if b ∈ e then 1 else 0) := by
  by_cases ha : a ∈ e <;> by_cases hb : b ∈ e <;>
    simp [ha,hb,hab]

private theorem double_inter_card (c : Cut) (e : Triple) {a b u v : Point}
    (ha : a ∈ c.A) (hb : b ∈ c.A) (hab : a ≠ b) (hu : u ∉ c.A) (hv : v ∉ c.A) (huv : u ≠ v) :
    (e ∩ (doubleExchange c ha hb hab hu hv huv).A).card =
      (e ∩ c.A).card - (e ∩ {a,b}).card + (e ∩ {u,v}).card := by
  change (e ∩ ((c.A \ {a,b}) ∪ {u,v})).card = _
  have H : e ∩ ((c.A \ {a,b}) ∪ {u,v}) = ((e ∩ c.A) \ (e ∩ {a,b})) ∪ (e ∩ {u,v}) := by
    ext z; simp only [mem_inter,mem_union,mem_sdiff]; tauto
  have Hsub : e ∩ ({a,b} : Finset Point) ⊆ e ∩ c.A :=
    fun _ hz => mem_inter.mpr ⟨(mem_inter.mp hz).1,pair_subset ha hb (mem_inter.mp hz).2⟩
  have Hd : Disjoint ((e ∩ c.A) \ (e ∩ ({a,b} : Finset Point))) (e ∩ {u,v}) := by
    apply disjoint_left.mpr
    intro z hz hz'
    have hzA := (mem_inter.mp (mem_sdiff.mp hz).1).2
    rcases (show z = u ∨ z = v by simpa using (mem_inter.mp hz').2) with rfl | rfl
    · exact hu hzA
    · exact hv hzA
  rw [H,card_union_of_disjoint Hd, card_sdiff_of_subset Hsub]

/-- Exact two-crossing exchange. The entering pair is owned by a mark whose
anchor stays, its endpoints are on no other marks, and the removed degree-two
A points occur together on one old pure A triple. -/
private theorem exit_double (P : Pack) (c : Cut) (hr : P.r c = 0)
    {a b k u v : Point} {e0 m : Triple} (ha : a ∈ c.A) (hb : b ∈ c.A)
    (hab : a ≠ b) (hak : a ≠ k) (hbk : b ≠ k) (hu : u ∉ c.A) (hv : v ∉ c.A) (huv : u ≠ v)
    (ha2 : P.pureARow c a = 2) (hb2 : P.pureARow c b = 2)
    (he0 : e0 ∈ P.byACard c 3) (hae : a ∈ e0) (hbe : b ∈ e0)
    (hm : m ∈ P.byACard c 1) (hM : m = {k,u,v})
    (hcu : P.b0Column c u = {m}) (hcv : P.b0Column c v = {m}) : P.B0Target := by
  let d := doubleExchange c ha hb hab hu hv huv
  let F := ((P.byACard c 3).filter (a ∈ ·)).erase e0
  let G := ((P.byACard c 3).filter (b ∈ ·)).erase e0
  have hOwn (e : Triple) (he : e ∈ P.triples) (heA : a ∈ e) (heB : b ∈ e) : e = e0 :=
    P.owner_unique he (mem_filter.mp he0).1 (by rw [card_pair hab])
      (pair_subset heA heB) (pair_subset hae hbe)
  have hOwnM (e : Triple) (he : e ∈ P.triples) (heu : u ∈ e) (hev : v ∈ e) : e = m :=
    P.owner_unique he (mem_filter.mp hm).1 (by rw [card_pair huv])
      (pair_subset heu hev) (by rw [hM]; exact pair_subset (by simp) (by simp))
  have hFG : Disjoint F G := by
    apply disjoint_left.mpr
    intro e he hg
    obtain ⟨hne,ht,ha'⟩ := mem_erase.mp he |>.imp_right mem_filter.mp
    exact hne (hOwn e (mem_filter.mp ht).1 ha' (mem_filter.mp (mem_of_mem_erase hg)).2)
  have haf : F.card = 1 := by
    change (((P.byACard c 3).filter (a ∈ ·)).erase e0).card = 1
    rw [card_erase_of_mem (mem_filter.mpr ⟨he0,hae⟩)]
    exact congrArg (· - 1) ha2
  have hbg : G.card = 1 := by
    change (((P.byACard c 3).filter (b ∈ ·)).erase e0).card = 1
    rw [card_erase_of_mem (mem_filter.mpr ⟨he0,hbe⟩)]
    exact congrArg (· - 1) hb2
  have hEq : P.byACard d 2 = F ∪ G := by
    ext e
    simp only [F,G,mem_union,mem_erase,mem_filter,Pack.byACard]
    by_cases he : e ∈ P.triples
    · simp only [he,true_and]
      have hn := old_not_two P c hr he
      have hle : (e ∩ c.A).card ≤ 3 := (card_le_card inter_subset_left).trans (P.card_each ⟨e,he⟩).le
      have hs : (e ∩ c.A).card = 0 ∨ (e ∩ c.A).card = 1 ∨ (e ∩ c.A).card = 3 := by omega
      change (e ∩ (doubleExchange c ha hb hab hu hv huv).A).card = 2 ↔ _
      rw [double_inter_card c e ha hb hab hu hv huv, pair_inter_card e hab, pair_inter_card e huv]
      rcases hs with h0 | h1 | h3
      · have hne : e ≠ m := fun H => by
          have hm1 := (mem_filter.mp hm).2
          rw [H,hm1] at h0
          cases h0
        have hnot : ¬(u ∈ e ∧ v ∈ e) := fun h => hne (hOwnM e he h.1 h.2)
        rw [h0]; simp only [Nat.zero_sub]; split <;> split <;> simp_all
      · have hnnew (h : e ≠ m) : u ∉ e ∧ v ∉ e := by
          constructor
          · intro H
            have J : e ∈ P.b0Column c u := mem_filter.mpr ⟨mem_filter.mpr ⟨he,h1⟩,H⟩
            exact h (by rwa [hcu,mem_singleton] at J)
          · intro H
            have J : e ∈ P.b0Column c v := mem_filter.mpr ⟨mem_filter.mpr ⟨he,h1⟩,H⟩
            exact h (by rwa [hcv,mem_singleton] at J)
        by_cases hh : e = m
        · subst e
          have hau : a ≠ u := fun h => hu (h ▸ ha)
          have hav : a ≠ v := fun h => hv (h ▸ ha)
          have hbu : b ≠ u := fun h => hu (h ▸ hb)
          have hbv : b ≠ v := fun h => hv (h ▸ hb)
          rw [h1,hM]
          simp [hak,hbk,hau,hav,hbu,hbv]
        · obtain ⟨hun,hvn⟩ := hnnew hh
          have H : 1 - ((if a ∈ e then 1 else 0) + (if b ∈ e then 1 else 0)) ≠ 2 := by omega
          simp [h1,hun,hvn,H]
      · have hsub : e ⊆ c.A := P.pureAAASubset c (mem_filter.mpr ⟨he,h3⟩)
        have hun : u ∉ e := fun h => hu (hsub h)
        have hvn : v ∉ e := fun h => hv (hsub h)
        have hboth (hh : e = e0) : a ∈ e ∧ b ∈ e := hh.symm ▸ ⟨hae,hbe⟩
        by_cases hA : a ∈ e <;> by_cases hB : b ∈ e
        · rw [ite_eq_left hA, ite_eq_left hB, ite_eq_right hun, ite_eq_right hvn, h3]
          simp [hOwn e he hA hB]
        · have hn : e ≠ e0 := fun h => hB (hboth h).2
          simp [h3,hun,hvn,hA,hB,hn]
        · have hn : e ≠ e0 := fun h => hA (hboth h).1
          simp [h3,hun,hvn,hA,hB,hn]
        · simp [h3,hun,hvn,hA,hB]
    · simp [he]
  refine ⟨d,Or.inr ?_⟩
  change (P.aaw d).card = 2
  rw [P.aaw_eq_byACard,hEq,card_union_of_disjoint hFG,haf,hbg]


private theorem matching_exit (P : Pack) (c : Cut) (hr : P.r c = 0)
    (hh : P.h c = 4) (hple : P.p c ≤ 5)
    (hcol : ∀ w ∈ c.W, (P.b0Column c w).card = 1) : P.B0Target := by
  by_contra H
  have hways (a w : Point) (ha : a ∈ c.A) (hw : w ∉ c.A) {e : Triple}
      (he : e ∈ P.byACard c 1) (hwe : w ∈ e) :
      ¬(P.pureARow c a + (if a ∈ e then 0 else 1) = 1 ∨
        P.pureARow c a + (if a ∈ e then 0 else 1) = 2) := by
    have hC := column_eq P c (hcol w (mem_sdiff.mpr ⟨mem_univ _,hw⟩)) he hwe
    intro hs
    apply H
    refine ⟨c.singleExchange ha hw,?_⟩
    rw [P.r_singleExchange_B0 c hr ha hw,hC]
    by_cases hn : a ∈ e
    · have hz : ({e} : Finset Triple).filter (a ∉ ·) = ∅ := by
        ext f; simp only [mem_filter,mem_singleton,notMem_empty,iff_false]; rintro ⟨rfl,h⟩; exact h hn
      simpa [hz,hn] using hs
    · have hz : ({e} : Finset Triple).filter (a ∉ ·) = {e} := by
        ext f; simp only [mem_filter,mem_singleton]; exact ⟨And.left,fun h => ⟨h,h.symm ▸ hn⟩⟩
      simpa [hz,hn] using hs
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (P.byACard c 1).card by change 0 < P.h c; omega)
  obtain ⟨k,hk,u,hu,v,hv,huv,hmForm⟩ := mark_form P c hm
  have hue : u ∈ m := by rw [hmForm]; simp
  have hve : v ∈ m := by rw [hmForm]; simp
  have hmk : k ∈ m := by rw [hmForm]; simp
  have hC (w : Point) (hw : w ∉ c.A) (hwm : w ∈ m) : P.b0Column c w = {m} :=
    column_eq P c (hcol w (mem_sdiff.mpr ⟨mem_univ _,hw⟩)) hm hwm
  have hnot1 (a : Point) (ha : a ∈ c.A) : P.pureARow c a ≠ 1 := by
    intro h
    have hno := hways a u ha hu hm hue
    by_cases hh : a ∈ m <;> simp [h,hh] at hno
  have hnot2k : P.pureARow c k ≠ 2 := by
    intro h
    have hno := hways k u hk hu hm hue
    simp [h,hmk] at hno
  have hkl := at_most_three P c hk
  have hkSplit : P.pureARow c k = 0 ∨ P.pureARow c k = 3 := by
    have h := hnot1 k hk; omega
  have hlow (a : Point) (ha : a ∈ c.A.erase k) : 2 ≤ P.pureARow c a := by
    obtain ⟨hak,ha⟩ := mem_erase.mp ha
    have ham : a ∉ m := by
      have hau : a ≠ u := fun h => hu (h ▸ ha)
      have hav : a ≠ v := fun h => hv (h ▸ ha)
      simp [hmForm,hak,hau,hav]
    have hno := hways a u ha hu hm hue
    simp [ham] at hno
    omega
  have hex (a : Point) (ha : a ∈ c.A.erase k) : P.pureARow c a = 2 := by
    have hl := hlow a ha
    have huA := at_most_three P c (mem_of_mem_erase ha)
    by_contra hneq
    have h3 : P.pureARow c a = 3 := by omega
    have hkPos := positive_at_full P c hk h3
    have hk3 : P.pureARow c k = 3 := by omega
    have Hs : ∑ _z ∈ (c.A.erase k).erase a, (2 : ℕ) ≤ ∑ z ∈ (c.A.erase k).erase a, P.pureARow c z :=
      sum_le_sum (fun z hz => hlow z (mem_of_mem_erase hz))
    rw [sum_const_nat (fun _ _ => rfl),card_erase_of_mem ha,card_erase_of_mem hk,c.card_A] at Hs
    have H1 := sum_erase_add (f := P.pureARow c) (c.A.erase k) ha
    have H2 := sum_erase_add (f := P.pureARow c) c.A hk
    rw [pure_sum P c] at H2
    omega
  have hprof : (P.p c = 4 ∧ P.pureARow c k = 0) ∨ (P.p c = 5 ∧ P.pureARow c k = 3) := by
    have hs := sum_erase_add (f := P.pureARow c) c.A hk
    rw [sum_const_nat hex,card_erase_of_mem hk,c.card_A,pure_sum P c] at hs
    omega
  have hp : 0 < P.p c := by
    rcases hprof with ⟨h,_⟩ | ⟨h,_⟩ <;> omega
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < (P.byACard c 3).card from hp)
  have e3 : e.card = 3 := P.card_each ⟨e,(mem_filter.mp he).1⟩
  have hn : 1 < (e.erase k).card := by
    by_cases heK : k ∈ e
    · rw [card_erase_of_mem heK,e3]; decide
    · rw [erase_eq_of_notMem heK,e3]; decide
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hn
  have haA := P.pureAAASubset c he (mem_of_mem_erase ha)
  have hbA := P.pureAAASubset c he (mem_of_mem_erase hb)
  have haK := (mem_erase.mp ha).1
  have hbK := (mem_erase.mp hb).1
  exact H (exit_double P c hr haA hbA hab haK hbK hu hv huv
    (hex a (mem_erase.mpr ⟨haK,haA⟩)) (hex b (mem_erase.mpr ⟨hbK,hbA⟩)) he
    (mem_of_mem_erase ha) (mem_of_mem_erase hb) hm hmForm (hC u hu hue) (hC v hv hve))

end B0HFour

/-- Exact h=4, p≤5 assembler field, for every Pack and old zero-crossing Cut.
Only the existence of a new r=1 or r=2 cut is asserted. -/
theorem Pack.zeroToPositive_of_h_four_p_le_five (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hh : P.h c = 4) (hp : P.p c ≤ 5) : P.B0Target := by
  have hq := B0HFour.q_le_eight P c
  have ht := P.tally c
  have hp' : 1 ≤ P.p c := by omega
  by_cases hs : ∃ w ∈ c.W, (P.b0Column c w).card = 0
  · obtain ⟨w,hw,hw0⟩ := hs
    obtain ⟨a,ha,hd⟩ := P.exists_small_pureARow c hp' (by omega)
    refine P.zeroToPositive_of_emptyColumn_smallDegree c hr ha (mem_sdiff.mp hw).2 ?_ hd
    intro e he hwe
    exact notMem_empty e (card_eq_zero.mp hw0 ▸ (mem_filter.mpr ⟨he,hwe⟩ : e ∈ P.b0Column c w))
  · exact B0HFour.matching_exit P c hr hh hp (B0HFour.column_one P c hh (fun w hw hz => hs ⟨w,hw,hz⟩))

#print axioms B0HFour.exit_double
#print axioms B0HFour.matching_exit
#print axioms Pack.zeroToPositive_of_h_four_p_le_five

end EFLF3.WeakCut
