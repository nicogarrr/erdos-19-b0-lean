module

public import EFLF3.WeakCut.B0FourExchange

@[expose] public section

open Finset
namespace EFLF3.WeakCut

/-- Marks incident with a W column. -/
def Pack.b0Column (P : Pack) (c : Cut) (w : Point) : Finset Triple :=
  (P.byACard c 1).filter (w ∈ ·)

private theorem Pack.b0PairOwners (P : Pack) {e f : Triple}
    (he : e ∈ P.triples) (hf : f ∈ P.triples) {a w : Point} (haw : a ≠ w)
    (hae : a ∈ e) (hwe : w ∈ e) (haf : a ∈ f) (hwf : w ∈ f) : e = f := by
  apply P.owner_unique he hf (q := {a,w}) (by rw [card_pair haw])
  · exact insert_subset_iff.mpr ⟨hae,singleton_subset_iff.mpr hwe⟩
  · exact insert_subset_iff.mpr ⟨haf,singleton_subset_iff.mpr hwf⟩

private theorem Pack.b0Old_not_two (P : Pack) (c : Cut) (hr : P.r c = 0)
    {e : Triple} (he : e ∈ P.triples) : (e ∩ c.A).card ≠ 2 := by
  intro h
  have hm : e ∈ P.byACard c 2 := mem_filter.mpr ⟨he,h⟩
  have hb : P.byACard c 2 = ∅ := by
    apply card_eq_zero.mp
    rw [← P.aaw_eq_byACard c]
    exact hr
  simp [hb] at hm

/-- Exact number of AAA and AWW contributors after a single exchange from r=0. -/
theorem Pack.r_singleExchange_B0 (P : Pack) (c : Cut) {a w : Point}
    (hr : P.r c = 0) (ha : a ∈ c.A) (hw : w ∉ c.A) :
    P.r (c.singleExchange ha hw) = P.pureARow c a +
      ((P.b0Column c w).filter (a ∉ ·)).card := by
  let F := (P.byACard c 3).filter (a ∈ ·)
  let G := (P.b0Column c w).filter (a ∉ ·)
  have hEq : P.byACard (c.singleExchange ha hw) 2 = F ∪ G := by
    ext e
    simp only [F,G,Pack.b0Column,Pack.byACard,mem_filter,mem_union]
    by_cases he : e ∈ P.triples
    · simp only [he,true_and]
      have hc : e.card = 3 := P.card_each ⟨e,he⟩
      have hle : (e ∩ c.A).card ≤ 3 := hc ▸ card_le_card inter_subset_left
      have hn := P.b0Old_not_two c hr he
      change (e ∩ insert w (c.A.erase a)).card = 2 ↔ _
      by_cases hwe : w ∈ e
      · have hn3 : (e ∩ c.A).card ≠ 3 := by
          intro h
          have hEq : e ∩ c.A = e := eq_of_subset_of_card_le inter_subset_left (by omega)
          exact hw (mem_inter.mp (hEq.symm ▸ hwe)).2
        rw [inter_insert_of_mem hwe, inter_erase, card_insert_of_notMem (by simp [hw])]
        by_cases hae : a ∈ e
        · rw [card_erase_of_mem (mem_inter.mpr ⟨hae,ha⟩)]
          simp only [hae,hwe,not_true_eq_false,and_false,and_true,or_false]
          omega
        · rw [erase_eq_of_notMem (fun h => hae (mem_inter.mp h).1)]
          simp only [hae,hwe,not_false_eq_true,and_false,and_true,false_or]
          omega
      · rw [inter_insert_of_notMem hwe,inter_erase]
        by_cases hae : a ∈ e
        · rw [card_erase_of_mem (mem_inter.mpr ⟨hae,ha⟩)]
          simp only [hae,hwe,not_true_eq_false,and_false,and_true,or_false]
          omega
        · rw [erase_eq_of_notMem (fun h => hae (mem_inter.mp h).1)]
          simp [hae,hwe,hn]
    · simp [he]
  have hd : Disjoint F G := by
    apply disjoint_left.mpr
    intro e hef heg
    exact (mem_filter.mp heg).2 ((mem_filter.mp hef).2)
  change (P.aaw _).card = F.card + G.card
  rw [P.aaw_eq_byACard,hEq,card_union_of_disjoint hd]

private theorem Pack.b0Column_split (P : Pack) (c : Cut) {a w : Point}
    (ha : a ∈ c.A) (hw : w ∉ c.A) :
    (P.b0Column c w).card = ((P.b0Column c w).filter (a ∉ ·)).card +
      ((P.b0Column c w).filter (a ∈ ·)).card ∧
    ((P.b0Column c w).filter (a ∈ ·)).card ≤ 1 := by
  constructor
  · simpa [add_comm] using
      (card_filter_add_card_filter_not (s := P.b0Column c w) (p := (a ∈ ·))).symm
  · apply card_le_one.mpr
    intro e he f hf
    obtain ⟨hee,hae⟩ := mem_filter.mp he
    obtain ⟨hff,haf⟩ := mem_filter.mp hf
    obtain ⟨hE,hwe⟩ := mem_filter.mp hee
    obtain ⟨hF,hwf⟩ := mem_filter.mp hff
    exact P.b0PairOwners (mem_filter.mp hE).1 (mem_filter.mp hF).1
      (fun h : a = w => hw (h ▸ ha)) hae hwe haf hwf

private theorem Pack.b0Column_sum (P : Pack) (c : Cut) :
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

private theorem Pack.b0Column_ge_three (P : Pack) (c : Cut) (hr : P.r c = 0)
    (H : ¬P.B0Target) {z a : Point} (hz : z ∈ c.A) (ha : a ∈ c.A)
    (hz0 : P.pureARow c z = 0) (ha1 : P.pureARow c a = 1) {w : Point} (hw : w ∈ c.W) :
    3 ≤ (P.b0Column c w).card := by
  have hwa := (mem_sdiff.mp hw).2
  have h₁ := P.r_singleExchange_B0 c hr ha hwa
  have h₀ := P.r_singleExchange_B0 c hr hz hwa
  obtain ⟨hs₁,hb₁⟩ := P.b0Column_split c ha hwa
  obtain ⟨hs₀,hb₀⟩ := P.b0Column_split c hz hwa
  have hn₁ : ¬(P.r (c.singleExchange ha hwa) = 1 ∨
      P.r (c.singleExchange ha hwa) = 2) := fun h => H ⟨_,h⟩
  have hn₀ : ¬(P.r (c.singleExchange hz hwa) = 1 ∨
      P.r (c.singleExchange hz hwa) = 2) := fun h => H ⟨_,h⟩
  omega

private theorem Pack.b0_exists_low_rows (P : Pack) (c : Cut)
    (hp1 : 1 ≤ P.p c) (hp2 : P.p c ≤ 2) :
    (∃ z ∈ c.A, P.pureARow c z = 0) ∧ (∃ a ∈ c.A, P.pureARow c a = 1) := by
  let F := P.byACard c 3
  have hb (e : Triple) (he : e ∈ F) : e.card ≤ 3 :=
    le_of_eq (P.card_each ⟨e,(mem_filter.mp he).1⟩)
  change 1 ≤ F.card at hp1
  change F.card ≤ 2 at hp2
  constructor
  · have hU := card_biUnion_le_card_mul F id 3 hb
    have hsub : ¬c.A ⊆ F.biUnion id := by
      intro h
      have hx := card_le_card h
      rw [c.card_A] at hx
      omega
    obtain ⟨z,hz⟩ := sdiff_nonempty.mpr hsub
    obtain ⟨hzA,hzU⟩ := mem_sdiff.mp hz
    refine ⟨z,hzA,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩
    intro e he
    obtain ⟨heF,hze⟩ := mem_filter.mp he
    exact hzU (mem_biUnion.mpr ⟨e,heF,hze⟩)
  · obtain ⟨e,he⟩ := card_pos.mp hp1
    have hc : e.card = 3 := P.card_each ⟨e,(mem_filter.mp he).1⟩
    let G := F.erase e
    have hG : G.card ≤ 1 := by
      change (F.erase e).card ≤ 1
      rw [card_erase_of_mem he]
      omega
    have hsub : ¬e ⊆ G.biUnion id := by
      intro h
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < e.card by omega)
      obtain ⟨f,hf,_⟩ := mem_biUnion.mp (h ha)
      have hz : G = {f} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hf) (by simpa using hG)).symm
      have h' : e ⊆ f := by simpa [hz] using h
      have hF : f ∈ F := mem_of_mem_erase hf
      have hEq := P.owner_unique (mem_filter.mp he).1 (mem_filter.mp hF).1
        (q := e) (by omega) (Subset.refl e) h'
      exact (mem_erase.mp hf).1 hEq.symm
    obtain ⟨a,ha⟩ := sdiff_nonempty.mpr hsub
    obtain ⟨hae,haG⟩ := mem_sdiff.mp ha
    refine ⟨a,P.pureAAASubset c he hae,?_⟩
    change (F.filter (a ∈ ·)).card = 1
    apply card_eq_one.mpr
    refine ⟨e,?_⟩
    ext f
    simp only [mem_filter,mem_singleton]
    refine ⟨fun ⟨hf,haf⟩ => ?_,fun h => h.symm ▸ ⟨he,hae⟩⟩
    by_contra hne
    exact haG (mem_biUnion.mpr ⟨f,mem_erase.mpr ⟨hne,hf⟩,haf⟩)

/-- With two AAA triples, a single exchange already attains r=1 or r=2. -/
theorem Pack.zeroToPositive_of_p_two_B0 (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 2) : P.B0Target := by
  by_contra H
  obtain ⟨⟨z,hz,hz0⟩,⟨a,ha,ha1⟩⟩ := P.b0_exists_low_rows c (by omega) (by omega)
  have hb := sum_le_sum (fun w hw => P.b0Column_ge_three c hr H hz ha hz0 ha1 hw)
  change (∑ _w ∈ c.W, (3 : ℕ)) ≤ ∑ w ∈ c.W, (P.b0Column c w).card at hb
  rw [sum_const_nat (fun _ _ => rfl),c.card_W,P.b0Column_sum] at hb
  have ht := P.tally c
  omega

#print axioms Pack.r_singleExchange_B0
#print axioms Pack.zeroToPositive_of_p_two_B0

/-- Literal cut with equally many old A vertices removed and W vertices added. -/
def Cut.substituteB0 (c : Cut) (X U : Finset Point)
    (hX : X ⊆ c.A) (hU : U ⊆ c.W) (hcard : X.card = U.card) : Cut :=
  ⟨(c.A \ X) ∪ U, by
    have hd : Disjoint (c.A \ X) U := disjoint_left.mpr fun x hx hu =>
      (mem_sdiff.mp (hU hu)).2 (mem_sdiff.mp hx).1
    rw [card_union_of_disjoint hd,card_sdiff_of_subset hX,c.card_A,← hcard]
    have h := card_le_card hX
    rw [c.card_A] at h
    omega⟩

/-- Exact split for arbitrary balanced exchanges from a zero cut. -/
theorem Pack.r_substituteB0 (P : Pack) (c : Cut) (X U : Finset Point)
    (hr : P.r c = 0) (hX : X ⊆ c.A) (hU : U ⊆ c.W) (hcard : X.card = U.card) :
    P.r (c.substituteB0 X U hX hU hcard) =
      ((P.byACard c 3).filter (fun e => (e ∩ X).card = 1)).card +
      (P.retainWWW c U).card + (P.retainRed c (c.A \ X) U).card +
      (P.retainBlue c (c.A \ X) U).card := by
  let S := c.A \ X
  let d := c.substituteB0 X U hX hU hcard
  let F := (P.byACard c 3).filter (fun e => (e ∩ X).card = 1)
  let C := P.retainWWW c U
  let R := P.retainRed c S U
  let B := P.retainBlue c S U
  have hd (e : Triple) : (e ∩ d.A).card = (e ∩ S).card + (e ∩ U).card := by
    change (e ∩ (S ∪ U)).card = _
    rw [inter_union_distrib_left]
    exact card_union_of_disjoint (disjoint_left.mpr fun a ha hu =>
      (mem_sdiff.mp (hU (mem_inter.mp hu).2)).2 (mem_sdiff.mp (mem_inter.mp ha).2).1)
  have hle (e : Triple) : (e ∩ S).card ≤ (e ∩ c.A).card := by
    apply card_le_card
    intro a ha
    exact mem_inter.mpr ⟨(mem_inter.mp ha).1,(mem_sdiff.mp (mem_inter.mp ha).2).1⟩
  have hAAA (e : Triple) (he : e ∈ P.byACard c 3) :
      (e ∩ d.A).card = 2 ↔ (e ∩ X).card = 1 := by
    have heA := P.pureAAASubset c he
    have heU : e ∩ U = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha =>
      (mem_sdiff.mp (hU (mem_inter.mp ha).2)).2 (heA (mem_inter.mp ha).1)
    have hs : e ∩ S = e \ (e ∩ X) := by
      ext a
      simp only [S,mem_inter,mem_sdiff]
      exact ⟨fun ⟨he',_,hn⟩ => ⟨he',fun h => hn h.2⟩,
        fun ⟨he',hn⟩ => ⟨he',heA he',fun h => hn ⟨he',h⟩⟩⟩
    have hc : e.card = 3 := P.card_each ⟨e,(mem_filter.mp he).1⟩
    have hi := card_le_card (s := e ∩ X) (t := e) inter_subset_left
    rw [hd,heU,card_empty,Nat.add_zero,hs,card_sdiff_of_subset inter_subset_left,hc]
    omega
  have heq : P.byACard d 2 = F ∪ C ∪ R ∪ B := by
    ext e
    simp only [F,C,R,B,Pack.retainWWW,Pack.retainRed,Pack.retainBlue,Pack.byACard,mem_union,mem_filter]
    constructor
    · intro ⟨he,hnew⟩
      have hc : e.card = 3 := P.card_each ⟨e,he⟩
      have hv := card_le_card (s := e ∩ c.A) (t := e) inter_subset_left
      have hne := P.b0Old_not_two c hr he
      by_cases h3 : (e ∩ c.A).card = 3
      · exact Or.inl (Or.inl (Or.inl ⟨⟨he,h3⟩,(hAAA e (mem_filter.mpr ⟨he,h3⟩)).mp hnew⟩))
      · rw [hd] at hnew
        have hs := hle e
        by_cases h0 : (e ∩ c.A).card = 0
        · exact Or.inl (Or.inl (Or.inr ⟨⟨he,h0⟩,by omega⟩))
        · have h1 : (e ∩ c.A).card = 1 := by omega
          by_cases hS0 : (e ∩ S).card = 0
          · exact Or.inr ⟨⟨he,h1⟩,hS0,by omega⟩
          · exact Or.inl (Or.inr ⟨⟨he,h1⟩,by omega,by omega⟩)
    · intro H
      have hs := hle e
      rcases H with ((⟨⟨he,hA⟩,hE⟩ | ⟨⟨he,hA⟩,hE⟩) | ⟨⟨he,_⟩,hS,hE⟩) | ⟨⟨he,_⟩,hS,hE⟩
      · exact ⟨he,(hAAA e (mem_filter.mpr ⟨he,hA⟩)).mpr hE⟩
      all_goals exact ⟨he,by rw [hd]; omega⟩
  have hFC : Disjoint F C := disjoint_left.mpr fun _ he hf => by
    have h := (mem_filter.mp (mem_filter.mp he).1).2
    have hh := (mem_filter.mp (mem_filter.mp hf).1).2
    omega
  have hFR : Disjoint F R := disjoint_left.mpr fun _ he hf => by
    have h := (mem_filter.mp (mem_filter.mp he).1).2
    have hh := (mem_filter.mp (mem_filter.mp hf).1).2
    omega
  have hFB : Disjoint F B := disjoint_left.mpr fun _ he hf => by
    have h := (mem_filter.mp (mem_filter.mp he).1).2
    have hh := (mem_filter.mp (mem_filter.mp hf).1).2
    omega
  have hCR : Disjoint C R := disjoint_left.mpr fun _ he hf => by
    have h := (mem_filter.mp (mem_filter.mp he).1).2
    have hh := (mem_filter.mp (mem_filter.mp hf).1).2
    omega
  have hCB : Disjoint C B := disjoint_left.mpr fun _ he hf => by
    have h := (mem_filter.mp (mem_filter.mp he).1).2
    have hh := (mem_filter.mp (mem_filter.mp hf).1).2
    omega
  have hRB : Disjoint R B := disjoint_left.mpr fun _ he hf => by
    have h := (mem_filter.mp he).2.1
    have hh := (mem_filter.mp hf).2.1
    omega
  change (P.aaw d).card = F.card + C.card + R.card + B.card
  rw [P.aaw_eq_byACard,heq,card_union_of_disjoint
    (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hFB,hCB⟩,hRB⟩),
    card_union_of_disjoint (disjoint_union_left.mpr ⟨hFR,hCR⟩),card_union_of_disjoint hFC]

private theorem Pack.b0Column_eq_three_of_p_one (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 1) (H : ¬P.B0Target) :
    P.h c = 12 ∧ P.q c = 0 ∧ ∀ w ∈ c.W, (P.b0Column c w).card = 3 := by
  obtain ⟨⟨z,hz,hz0⟩,⟨a,ha,ha1⟩⟩ := P.b0_exists_low_rows c (by omega) (by omega)
  have hb (w : Point) (hw : w ∈ c.W) := P.b0Column_ge_three c hr H hz ha hz0 ha1 hw
  have hs := sum_le_sum hb
  rw [sum_const_nat (fun _ _ => rfl),c.card_W,P.b0Column_sum] at hs
  have ht := P.tally c
  have hh : P.h c = 12 := by omega
  refine ⟨hh,by omega,?_⟩
  intro w hw
  have Hsum : ∑ u ∈ c.W, (3 : ℕ) = ∑ u ∈ c.W, (P.b0Column c u).card := by
    rw [sum_const_nat (fun _ _ => rfl),c.card_W,P.b0Column_sum,hh]
  exact ((sum_eq_sum_iff_of_le hb).mp Hsum w hw).symm

private theorem Pack.b0Anchor_in_unique_AAA (P : Pack) (c : Cut) (hr : P.r c = 0)
    (H : ¬P.B0Target) {T : Triple} (hT : P.byACard c 3 = {T})
    {w : Point} (hw : w ∈ c.W) (hb : (P.b0Column c w).card = 3)
    {e : Triple} (he : e ∈ P.b0Column c w) {a : Point} (ha : a ∈ c.A) (hae : a ∈ e) :
    a ∈ T := by
  by_contra hn
  have h0 : P.pureARow c a = 0 := by simp [Pack.pureARow,hT,hn]
  have hnA := (mem_sdiff.mp hw).2
  obtain ⟨hs,hb'⟩ := P.b0Column_split c ha hnA
  have hp : 0 < ((P.b0Column c w).filter (a ∈ ·)).card :=
    card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hae⟩⟩
  have hf := P.r_singleExchange_B0 c hr ha hnA
  exact H ⟨c.singleExchange ha hnA,Or.inr (by omega)⟩

#print axioms Pack.r_substituteB0

private theorem Pack.b0Column_anchor_support (P : Pack) (c : Cut) {w : Point}
    (hw : w ∈ c.W) :
    ((P.b0Column c w).biUnion (fun e => e ∩ c.A)).card = (P.b0Column c w).card := by
  let F := P.b0Column c w
  have hd : (↑F : Set Triple).PairwiseDisjoint (fun e => e ∩ c.A) := by
    intro e he f hf hne
    apply disjoint_left.mpr
    intro a hae haf
    change e ∈ F at he
    change f ∈ F at hf
    exact hne <| P.b0PairOwners (mem_filter.mp (mem_filter.mp he).1).1
      (mem_filter.mp (mem_filter.mp hf).1).1
      (fun h : a = w => (mem_sdiff.mp hw).2 (h ▸ (mem_inter.mp hae).2))
      (mem_inter.mp hae).1 (mem_filter.mp he).2 (mem_inter.mp haf).1 (mem_filter.mp hf).2
  change (F.biUnion _).card = F.card
  rw [card_biUnion hd]
  calc
    ∑ e ∈ F, (e ∩ c.A).card = F.card * 1 :=
      sum_const_nat fun e he => (mem_filter.mp (mem_filter.mp he).1).2
    _ = F.card := Nat.mul_one _

private theorem Pack.b0_exists_nonmark_pair (P : Pack) (c : Cut) (hh : P.h c < 28) :
    ∃ U ∈ c.W.powersetCard 2, ∀ e ∈ P.byACard c 1, ¬ U ⊆ e := by
  let F := P.byACard c 1
  let I := F.image (fun e => e ∩ c.W)
  have hI := card_image_le (s := F) (f := fun e => e ∩ c.W)
  have hn : ¬ c.W.powersetCard 2 ⊆ I := by
    intro H
    have Hc := card_le_card H
    rw [card_powersetCard,c.card_W] at Hc
    change 28 ≤ I.card at Hc
    change I.card ≤ F.card at hI
    change F.card < 28 at hh
    omega
  obtain ⟨U,hU⟩ := sdiff_nonempty.mpr hn
  obtain ⟨hUC,hUI⟩ := mem_sdiff.mp hU
  refine ⟨U,hUC,fun e he hUe => hUI ?_⟩
  obtain ⟨hUW,hU2⟩ := mem_powersetCard.mp hUC
  have hE : (e ∩ c.W).card = 2 := by
    have hs := c.card_inter_A_add_W e
    have ha : (e ∩ c.A).card = 1 := (mem_filter.mp he).2
    have hc : e.card = 3 := P.card_each ⟨e,(mem_filter.mp he).1⟩
    omega
  refine mem_image.mpr ⟨e,he,?_⟩
  symm
  exact eq_of_subset_of_card_le (fun _ hx => mem_inter.mpr ⟨hUe hx,hUW hx⟩) (by omega)

/-- One AAA triple: under failure of single exchanges, retain one AAA point
and enter a nonmarked W pair. Each endpoint has one mark at the retained point. -/
theorem Pack.zeroToPositive_of_p_one_B0 (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 1) : P.B0Target := by
  by_contra H
  obtain ⟨hh,hq,hb⟩ := P.b0Column_eq_three_of_p_one c hr hp H
  obtain ⟨T,hT⟩ := card_eq_one.mp hp
  have hTm : T ∈ P.byACard c 3 := by simp [hT]
  have hTA := P.pureAAASubset c hTm
  have hTc : T.card = 3 := P.card_each ⟨T,(mem_filter.mp hTm).1⟩
  obtain ⟨a,haT⟩ := card_pos.mp (show 0 < T.card by omega)
  let X := T.erase a
  have hX : X ⊆ c.A := fun _ hx => hTA (mem_of_mem_erase hx)
  have hX2 : X.card = 2 := by simp [X,haT,hTc]
  let S := c.A \ X
  have haS : a ∈ S := mem_sdiff.mpr ⟨hTA haT,by simp [X]⟩
  obtain ⟨U,hU,hUm⟩ := P.b0_exists_nonmark_pair c (by omega)
  obtain ⟨hUW,hU2⟩ := mem_powersetCard.mp hU
  obtain ⟨w,v,hwv,rfl⟩ := card_eq_two.mp hU2
  have hw : w ∈ c.W := hUW (by simp)
  have hv : v ∈ c.W := hUW (by simp)
  have hTS (x : Point) (hx : x ∈ T) (hxs : x ∈ S) : x = a := by
    by_contra hn
    exact (mem_sdiff.mp hxs).2 (mem_erase.mpr ⟨hn,hx⟩)
  have hA (y : Point) (hy : y ∈ c.W) :
      ∃ e ∈ P.b0Column c y, a ∈ e := by
    let M := (P.b0Column c y).biUnion (fun e => e ∩ c.A)
    have hm : M ⊆ T := by
      intro x hx
      obtain ⟨e,he,hxe⟩ := mem_biUnion.mp hx
      exact P.b0Anchor_in_unique_AAA c hr H hT hy (hb y hy) he
        (mem_inter.mp hxe).2 (mem_inter.mp hxe).1
    have hmc : M.card = 3 := (P.b0Column_anchor_support c hy).trans (hb y hy)
    have hme : M = T := eq_of_subset_of_card_le hm (by omega)
    have ham : a ∈ M := hme.symm ▸ haT
    obtain ⟨e,he,hae⟩ := mem_biUnion.mp ham
    exact ⟨e,he,(mem_inter.mp hae).1⟩
  obtain ⟨e,he,hae⟩ := hA w hw
  obtain ⟨f,hf,haf⟩ := hA v hv
  have hwE := (mem_filter.mp he).2
  have hvF := (mem_filter.mp hf).2
  have heM := (mem_filter.mp he).1
  have hfM := (mem_filter.mp hf).1
  have hnV : v ∉ e := fun h => hUm e heM (insert_subset_iff.mpr ⟨hwE,singleton_subset_iff.mpr h⟩)
  have hnW : w ∉ f := fun h => hUm f hfM (insert_subset_iff.mpr ⟨h,singleton_subset_iff.mpr hvF⟩)
  have hef : e ≠ f := fun h => hnV (h.symm ▸ hvF)
  have hRed : P.retainRed c S {w,v} = {e,f} := by
    ext g
    simp only [Pack.retainRed,mem_filter,mem_insert,mem_singleton]
    constructor
    · intro ⟨hgM,hgS,hgU⟩
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (g ∩ S).card by omega)
      obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (g ∩ {w,v}).card by omega)
      obtain ⟨hxg,hxs⟩ := mem_inter.mp hx
      obtain ⟨hyg,hywv⟩ := mem_inter.mp hy
      have hyW := hUW hywv
      have hxA := (mem_sdiff.mp hxs).1
      have hm : g ∈ P.b0Column c y := mem_filter.mpr ⟨hgM,hyg⟩
      have hxT := P.b0Anchor_in_unique_AAA c hr H hT hyW (hb y hyW) hm hxA hxg
      have hxa := hTS x hxT hxs
      have hag : a ∈ g := hxa ▸ hxg
      rcases mem_insert.mp hywv with hyw | hyv
      · subst y
        exact Or.inl (P.b0PairOwners (mem_filter.mp hgM).1 (mem_filter.mp heM).1
          (fun h : a = w => (mem_sdiff.mp hw).2 (h ▸ hTA haT)) hag hyg hae hwE)
      · have hyv' := mem_singleton.mp hyv
        subst y
        exact Or.inr (P.b0PairOwners (mem_filter.mp hgM).1 (mem_filter.mp hfM).1
          (fun h : a = v => (mem_sdiff.mp hv).2 (h ▸ hTA haT)) hag hyg haf hvF)
    · have hS1 (g : Triple) (hg : g ∈ P.byACard c 1) (hag : a ∈ g) : (g ∩ S).card = 1 := by
        have hp' := card_pos.mpr ⟨a,mem_inter.mpr ⟨hag,haS⟩⟩
        have hle : (g ∩ S).card ≤ (g ∩ c.A).card := card_le_card fun _ h =>
          mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩
        have ho : (g ∩ c.A).card = 1 := (mem_filter.mp hg).2
        omega
      rintro (hge | hgf)
      · subst g
        refine ⟨heM,hS1 e heM hae,?_⟩
        rw [inter_insert_of_mem hwE]
        simp [hnV]
      · subst g
        refine ⟨hfM,hS1 f hfM haf,?_⟩
        rw [inter_insert_of_notMem hnW]
        simp [hvF]
  have hBlue : P.retainBlue c S {w,v} = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro g hg
    obtain ⟨hgM,_,hgU⟩ := mem_filter.mp hg
    have hp' : g ∩ {w,v} = {w,v} := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hUm g hgM (hp' ▸ inter_subset_left)
  have hWWW : P.retainWWW c {w,v} = ∅ := by
    have hQ : P.byACard c 0 = ∅ := card_eq_zero.mp hq
    simp [Pack.retainWWW,hQ]
  have hF : ((P.byACard c 3).filter (fun g => (g ∩ X).card = 1)) = ∅ := by
    have hTX : T ∩ X = X := inter_eq_right.mpr (erase_subset a T)
    simp [hT,hTX,hX2]
  have hcard : X.card = ({w,v} : Finset Point).card := hX2.trans hU2.symm
  refine H ⟨c.substituteB0 X {w,v} hX hUW hcard, Or.inr ?_⟩
  rw [P.r_substituteB0 c X {w,v} hr hX hUW hcard,hF,hWWW,hBlue]
  change 0 + 0 + (P.retainRed c S {w,v}).card + 0 = 2
  simp [hRed,hef]

#print axioms Pack.zeroToPositive_of_p_one_B0

private theorem Pack.b0_pzero_column_pos (P : Pack) (c : Cut) (hr : P.r c = 0)
    (hp : P.p c = 0) (H : ¬P.B0Target) {w : Point} (hw : w ∈ c.W)
    (hb : 0 < (P.b0Column c w).card) : 4 ≤ (P.b0Column c w).card := by
  have hp0 : P.byACard c 3 = ∅ := card_eq_zero.mp hp
  have h0 (a : Point) : P.pureARow c a = 0 := by simp [Pack.pureARow,hp0]
  have hnA := (mem_sdiff.mp hw).2
  rcases (show (P.b0Column c w).card = 1 ∨ (P.b0Column c w).card = 2 ∨
      (P.b0Column c w).card = 3 ∨ 4 ≤ (P.b0Column c w).card by omega) with h1 | h2 | h3 | h4
  · let M := (P.b0Column c w).biUnion (fun e => e ∩ c.A)
    have hM := (P.b0Column_anchor_support c hw).trans h1
    have hsub : ¬c.A ⊆ M := by
      intro H'
      have hx := card_le_card H'
      rw [c.card_A] at hx
      change M.card = 1 at hM
      omega
    obtain ⟨a,ha⟩ := sdiff_nonempty.mpr hsub
    obtain ⟨haA,haM⟩ := mem_sdiff.mp ha
    have hz : ((P.b0Column c w).filter (a ∈ ·)).card = 0 := by
      apply card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr _)
      intro e he
      exact haM (mem_biUnion.mpr ⟨e,(mem_filter.mp he).1,mem_inter.mpr ⟨(mem_filter.mp he).2,haA⟩⟩)
    obtain ⟨hs,_⟩ := P.b0Column_split c haA hnA
    have hf := P.r_singleExchange_B0 c hr haA hnA
    exact (H ⟨c.singleExchange haA hnA,Or.inl (by rw [h0] at hf; omega)⟩).elim
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < c.A.card by rw [c.card_A]; decide)
    obtain ⟨hs,hh⟩ := P.b0Column_split c ha hnA
    have hf := P.r_singleExchange_B0 c hr ha hnA
    rw [h0] at hf
    exact (H ⟨c.singleExchange ha hnA,by omega⟩).elim
  · obtain ⟨e,he⟩ := card_pos.mp hb
    have heM := (mem_filter.mp he).1
    have ha1 : (e ∩ c.A).card = 1 := (mem_filter.mp heM).2
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (e ∩ c.A).card by omega)
    obtain ⟨hae,haA⟩ := mem_inter.mp ha
    obtain ⟨hs,hh⟩ := P.b0Column_split c haA hnA
    have ht : 0 < ((P.b0Column c w).filter (a ∈ ·)).card :=
      card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hae⟩⟩
    have hf := P.r_singleExchange_B0 c hr haA hnA
    rw [h0] at hf
    exact (H ⟨c.singleExchange haA hnA,Or.inr (by omega)⟩).elim
  · exact h4

private theorem Pack.b0Column_le_active (P : Pack) (c : Cut) {w : Point} (hwW : w ∈ c.W) :
    (P.b0Column c w).card + 1 ≤ (c.W.filter (fun v => 0 < (P.b0Column c v).card)).card
    ∨ (P.b0Column c w).card = 0 := by
  let F := P.b0Column c w
  by_cases h : F.card = 0
  · exact Or.inr h
  · left
    let S := c.W.filter (fun v => 0 < (P.b0Column c v).card)
    let g (e : Triple) := (e ∩ c.W).erase w
    have hpos : 0 < F.card := by omega
    have hwS : w ∈ S := mem_filter.mpr ⟨hwW,hpos⟩
    have hd : (↑F : Set Triple).PairwiseDisjoint g := by
      intro e he f hf hne
      apply disjoint_left.mpr
      intro v hv hv'
      change v ∈ (e ∩ c.W).erase w at hv
      change v ∈ (f ∩ c.W).erase w at hv'
      change e ∈ F at he
      change f ∈ F at hf
      exact hne <| P.b0PairOwners (mem_filter.mp (mem_filter.mp he).1).1
        (mem_filter.mp (mem_filter.mp hf).1).1 (mem_erase.mp hv).1
        (mem_inter.mp (mem_of_mem_erase hv)).1 (mem_filter.mp he).2
        (mem_inter.mp (mem_of_mem_erase hv')).1 (mem_filter.mp hf).2
    have hg (e : Triple) (he : e ∈ F) : (g e).card = 1 := by
      have hM := (mem_filter.mp he).1
      have hc : e.card = 3 := P.card_each ⟨e,(mem_filter.mp hM).1⟩
      have ha : (e ∩ c.A).card = 1 := (mem_filter.mp hM).2
      have hs := c.card_inter_A_add_W e
      change ((e ∩ c.W).erase w).card = 1
      rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp he).2,hwW⟩)]
      omega
    have hsubset : F.biUnion g ⊆ S.erase w := by
      intro v hv
      obtain ⟨e,he,hve⟩ := mem_biUnion.mp hv
      obtain ⟨hn,hvew⟩ := mem_erase.mp hve
      obtain ⟨hve,hw⟩ := mem_inter.mp hvew
      exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hw,
        card_pos.mpr ⟨e,mem_filter.mpr ⟨(mem_filter.mp he).1,hve⟩⟩⟩⟩
    have hle := card_le_card hsubset
    rw [card_biUnion hd,sum_const_nat hg,Nat.mul_one,card_erase_of_mem hwS] at hle
    change F.card + 1 ≤ S.card
    have hSpos := card_pos.mpr ⟨w,hwS⟩
    omega

private theorem Pack.b0_pzero_www_for_pair (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 0) (H : ¬P.B0Target)
    {w v : Point} (hw : w ∈ c.W) (hv : v ∈ c.W)
    (h4 : (P.b0Column c w).card = 4) (h0 : (P.b0Column c v).card = 0) :
    ∃ g ∈ P.byACard c 0, ({w,v} : Finset Point) ⊆ g := by
  let F := P.b0Column c w
  have hvw : w ≠ v := by
    intro h
    subst v
    omega
  have hvN : ∀ g ∈ P.byACard c 1, v ∉ g := by
    intro g hg hvg
    exact notMem_empty g (card_eq_zero.mp h0 ▸ mem_filter.mpr ⟨hg,hvg⟩)
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < F.card by exact h4.symm ▸ (by decide : 0 < 4))
  have hcard : (F.erase e).card = 3 := by
    rw [card_erase_of_mem he]
    change F.card = 4 at h4
    omega
  obtain ⟨f,hf⟩ := card_pos.mp (show 0 < (F.erase e).card by omega)
  obtain ⟨hfe,hf⟩ := mem_erase.mp hf
  obtain ⟨heM,hwe⟩ := mem_filter.mp he
  obtain ⟨hfM,hwf⟩ := mem_filter.mp hf
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (e ∩ c.A).card = 1 from (mem_filter.mp heM).2)
  obtain ⟨b,hb⟩ := card_eq_one.mp (show (f ∩ c.A).card = 1 from (mem_filter.mp hfM).2)
  have hae : a ∈ e ∩ c.A := ha.symm ▸ mem_singleton_self a
  have hbf : b ∈ f ∩ c.A := hb.symm ▸ mem_singleton_self b
  have haw : a ≠ w := fun h => (mem_sdiff.mp hw).2 (h ▸ (mem_inter.mp hae).2)
  have hbw : b ≠ w := fun h => (mem_sdiff.mp hw).2 (h ▸ (mem_inter.mp hbf).2)
  have hab : a ≠ b := by
    intro h
    subst b
    exact hfe (P.b0PairOwners (mem_filter.mp hfM).1 (mem_filter.mp heM).1 haw
      (mem_inter.mp hbf).1 hwf (mem_inter.mp hae).1 hwe)
  let X : Finset Point := {a,b}
  let U : Finset Point := {w,v}
  let S := c.A \ X
  have hX : X ⊆ c.A := insert_subset_iff.mpr ⟨(mem_inter.mp hae).2,
    singleton_subset_iff.mpr (mem_inter.mp hbf).2⟩
  have hU : U ⊆ c.W := insert_subset_iff.mpr ⟨hw,singleton_subset_iff.mpr hv⟩
  have hbal : X.card = U.card := by simp [X,U,hab,hvw]
  have hU2 : U.card = 2 := card_pair hvw
  have hW (g : Triple) (hg : g ∈ P.byACard c 1) : (g ∩ U).card = 1 ↔ w ∈ g := by
    have heq : g ∩ U = g ∩ {w} := by
      ext x
      simp only [U,mem_inter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨hx,rfl | rfl⟩
        · exact ⟨hx,rfl⟩
        · exact (hvN g hg hx).elim
      · exact fun ⟨hx,hh⟩ => ⟨hx,Or.inl hh⟩
    rw [heq]
    by_cases H' : w ∈ g <;> simp [H']
  have hS (g : Triple) (hg : g ∈ P.byACard c 1) :
      (g ∩ S).card = 1 ↔ a ∉ g ∧ b ∉ g := by
    obtain ⟨k,hk⟩ := card_eq_one.mp (show (g ∩ c.A).card = 1 from (mem_filter.mp hg).2)
    have hs : g ∩ S = {k} \ X := by
      rw [← hk]
      ext x
      simp only [S,mem_inter,mem_sdiff,and_assoc]
    rw [hs]
    have ha' : a ∈ g ↔ a = k := by
      rw [← mem_singleton,← hk,mem_inter]
      exact ⟨fun hm => ⟨hm,(mem_inter.mp hae).2⟩,And.left⟩
    have hb' : b ∈ g ↔ b = k := by
      rw [← mem_singleton,← hk,mem_inter]
      exact ⟨fun hm => ⟨hm,(mem_inter.mp hbf).2⟩,And.left⟩
    rw [ha',hb']
    by_cases hh : k ∈ X
    · have hz : ({k} : Finset Point) \ X = ∅ := sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hh)
      rw [hz,card_empty]
      have hh' : k = a ∨ k = b := by simpa [X] using hh
      rcases hh' with hka | hkb
      · simp [hka]
      · simp [hkb]
    · have hz : ({k} : Finset Point) \ X = {k} := by
        ext x
        simp only [mem_sdiff,mem_singleton]
        exact ⟨And.left,fun h => ⟨h,by simpa [h] using hh⟩⟩
      have hh' : k ≠ a ∧ k ≠ b := by simpa [X] using hh
      simp [hz,Ne.symm hh'.1,Ne.symm hh'.2]
  have hRed : P.retainRed c S U = F.filter (fun g => ¬(a ∈ g ∨ b ∈ g)) := by
    ext g
    simp only [Pack.retainRed,F,Pack.b0Column,mem_filter]
    constructor
    · rintro ⟨hg,hs,hu⟩
      exact ⟨⟨hg,(hW g hg).mp hu⟩,not_or.mpr ((hS g hg).mp hs)⟩
    · rintro ⟨⟨hg,hwg⟩,hn⟩
      exact ⟨hg,(hS g hg).mpr (not_or.mp hn),(hW g hg).mpr hwg⟩
  have hDrop : F.filter (fun g => a ∈ g ∨ b ∈ g) = {e,f} := by
    ext g
    simp only [mem_filter,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hg,ha' | hb'⟩
      · exact Or.inl (P.b0PairOwners (mem_filter.mp (mem_filter.mp hg).1).1 (mem_filter.mp heM).1
          haw ha' (mem_filter.mp hg).2 (mem_inter.mp hae).1 hwe)
      · exact Or.inr (P.b0PairOwners (mem_filter.mp (mem_filter.mp hg).1).1 (mem_filter.mp hfM).1
          hbw hb' (mem_filter.mp hg).2 (mem_inter.mp hbf).1 hwf)
    · rintro (hge | hgf)
      · exact hge.symm ▸ ⟨he,Or.inl (mem_inter.mp hae).1⟩
      · exact hgf.symm ▸ ⟨hf,Or.inr (mem_inter.mp hbf).1⟩
  have hRc : (P.retainRed c S U).card = 2 := by
    have hs := card_filter_add_card_filter_not (s := F) (fun g => a ∈ g ∨ b ∈ g)
    rw [hDrop,card_pair (Ne.symm hfe),← hRed] at hs
    change F.card = 4 at h4
    omega
  have hBc : P.retainBlue c S U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro g hg
    obtain ⟨hgM,_,hgc⟩ := mem_filter.mp hg
    have hgU : g ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hvN g hgM (mem_inter.mp (hgU.symm ▸ (show v ∈ U by simp [U]))).1
  have hF0 : P.byACard c 3 = ∅ := card_eq_zero.mp hp
  have hwp : 0 < (P.retainWWW c U).card := by
    by_contra hh'
    have hf := P.r_substituteB0 c X U hr hX hU hbal
    change P.r _ = _ + _ + (P.retainRed c S U).card + (P.retainBlue c S U).card at hf
    rw [hF0,filter_empty,hBc,card_empty,hRc] at hf
    exact H ⟨c.substituteB0 X U hX hU hbal,Or.inr (by omega)⟩
  obtain ⟨g,hg⟩ := card_pos.mp hwp
  obtain ⟨hgQ,hg2⟩ := mem_filter.mp hg
  have hgU : g ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by omega)
  refine ⟨g,hgQ,?_⟩
  change U ⊆ g
  rw [← hgU]
  exact inter_subset_left

/-- No pure A triples: active mark support and the WWW pair budget give a
literal positive cut. The h premise keeps this theorem in the high-h lane. -/
theorem Pack.zeroToPositive_of_p_zero_highH_B0 (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 0) (hh : 5 ≤ P.h c) : P.B0Target := by
  by_contra H
  let b (w : Point) := (P.b0Column c w).card
  let S := c.W.filter (fun w => 0 < b w)
  let D := S.filter (fun w => b w = 4)
  let I := c.W \ S
  have hsum : ∑ w ∈ S, b w = 2 * P.h c := by
    change ∑ w ∈ c.W.filter (fun w => 0 < b w), b w = 2 * P.h c
    rw [sum_filter]
    calc
      _ = ∑ w ∈ c.W, b w := by
        apply sum_congr rfl
        intro w _
        split <;> omega
      _ = 2 * P.h c := (P.b0Column_sum c).trans (Nat.mul_comm ..)
  have hs0 : 0 < S.card := by
    by_contra hn
    have hz : S = ∅ := card_eq_zero.mp (by omega)
    rw [hz,sum_empty] at hsum
    omega
  have hsW : S ⊆ c.W := filter_subset _ _
  have hdeg (w : Point) (hwS : w ∈ S) : 4 ≤ b w ∧ b w + 1 ≤ S.card := by
    obtain ⟨hw,hbw⟩ := mem_filter.mp hwS
    exact ⟨P.b0_pzero_column_pos c hr hp H hw hbw,
      (P.b0Column_le_active c hw).resolve_right (Nat.ne_of_gt hbw)⟩
  have hs5 : 5 ≤ S.card := by
    obtain ⟨w,hw⟩ := card_pos.mp hs0
    obtain ⟨h1,h2⟩ := hdeg w hw
    omega
  have hlow : S.card * 4 ≤ 2 * P.h c := by
    have hs := sum_le_sum (fun w hw => (hdeg w hw).1)
    rwa [sum_const_nat (fun _ _ => rfl),hsum] at hs
  have ht := P.tally c
  have hs6 : S.card ≤ 6 := by omega
  have hi : I.card = 8 - S.card := by
    change (c.W \ S).card = _
    rw [card_sdiff_of_subset hsW,c.card_W]
  have hcount : D.card * I.card ≤ P.q c * 3 := by
    let G := P.byACard c 0
    let C := G.biUnion (powersetCard 2)
    let f (x : Point × Point) : Finset Point := {x.1,x.2}
    let M := (D ×ˢ I).image f
    have hf : Set.InjOn f (↑(D ×ˢ I) : Set (Point × Point)) := by
      intro x hx y hy hxy
      change x ∈ D ×ˢ I at hx
      change y ∈ D ×ˢ I at hy
      obtain ⟨hxD,hxI⟩ := mem_product.mp hx
      obtain ⟨hyD,hyI⟩ := mem_product.mp hy
      have hxS := (mem_filter.mp hxD).1
      have hxNI := (mem_sdiff.mp hxI).2
      have hyS := (mem_filter.mp hyD).1
      have hyNI := (mem_sdiff.mp hyI).2
      have hxx : x.1 ∈ f y := hxy ▸ (show x.1 ∈ f x by simp [f])
      have hyy : x.2 ∈ f y := hxy ▸ (show x.2 ∈ f x by simp [f])
      simp only [f,mem_insert,mem_singleton] at hxx hyy
      exact Prod.ext (hxx.resolve_right (fun h => hyNI (h ▸ hxS)))
        (hyy.resolve_left (fun h => hxNI (h.symm ▸ hyS)))
    have hm : M ⊆ C := by
      intro Q hQ
      obtain ⟨⟨w,v⟩,hmem,rfl⟩ := mem_image.mp hQ
      obtain ⟨hwD,hvI⟩ := mem_product.mp hmem
      obtain ⟨hwS,hwD⟩ := mem_filter.mp hwD
      obtain ⟨hvW,hvN⟩ := mem_sdiff.mp hvI
      have hv0 : b v = 0 := by
        by_contra hh'
        exact hvN (mem_filter.mpr ⟨hvW,Nat.pos_of_ne_zero hh'⟩)
      obtain ⟨g,hg,hsub⟩ := P.b0_pzero_www_for_pair c hr hp H (hsW hwS) hvW hwD hv0
      refine mem_biUnion.mpr ⟨g,hg,mem_powersetCard.mpr ⟨hsub,?_⟩⟩
      exact card_pair (fun h : w = v => hvN (h ▸ hwS))
    have hC := card_biUnion_le_card_mul G (powersetCard 2) 3 (fun g hg => by
      have hc : g.card = 3 := P.card_each ⟨g,(mem_filter.mp hg).1⟩
      simp [card_powersetCard,hc])
    have hM := card_le_card hm
    have hEq : M.card = D.card * I.card := by
      change ((D ×ˢ I).image f).card = _
      rw [card_image_of_injOn hf,card_product]
    change M.card ≤ C.card at hM
    change C.card ≤ P.q c * 3 at hC
    omega
  rcases (show S.card = 5 ∨ S.card = 6 by omega) with h5 | h6
  · have hd : D = S := filter_true_of_mem (fun w hw => by
      obtain ⟨h1,h2⟩ := hdeg w hw
      omega)
    rw [h5] at hlow hi
    rw [hd,h5,hi] at hcount
    omega
  · have hD : S.card * 5 ≤ 2 * P.h c + D.card := by
      have hb (w : Point) (hw : w ∈ S) : 5 ≤ b w + if b w = 4 then 1 else 0 := by
        obtain ⟨h1,_⟩ := hdeg w hw
        split <;> omega
      have Hs := sum_le_sum hb
      rw [sum_const_nat (fun _ _ => rfl),sum_add_distrib,hsum,← sum_filter,← card_eq_sum_ones] at Hs
      exact Hs
    rw [h6] at hD hlow hi
    rw [hi] at hcount
    omega

#print axioms Pack.zeroToPositive_of_p_zero_highH_B0

private theorem Pack.b0_pureA_sum (P : Pack) (c : Cut) :
    ∑ a ∈ c.A, P.pureARow c a = P.p c * 3 := by
  let F := P.byACard c 3
  calc
    ∑ a ∈ c.A, P.pureARow c a = ∑ a ∈ c.A, ∑ e ∈ F, if a ∈ e then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro a _
      unfold Pack.pureARow
      rw [card_eq_sum_ones,sum_filter]
    _ = ∑ e ∈ F, ∑ a ∈ c.A, if a ∈ e then (1 : ℕ) else 0 := sum_comm
    _ = P.p c * 3 := by
      change _ = F.card * 3
      apply sum_const_nat
      intro e he
      rw [← sum_filter,← card_eq_sum_ones,filter_mem_eq_inter,inter_comm]
      exact (mem_filter.mp he).2

private theorem Pack.b0_aDegree_le (P : Pack) (c : Cut) {a : Point} (ha : a ∈ c.A) :
    P.pureARow c a ≤ 3 ∧ (P.pureARow c a = 3 → ∀ z ∈ c.A, 0 < P.pureARow c z) := by
  let F := (P.byACard c 3).filter (a ∈ ·)
  let g (e : Triple) := e.erase a
  have hd : (↑F : Set Triple).PairwiseDisjoint g := by
    intro e he f hf hne
    change e ∈ F at he
    change f ∈ F at hf
    apply disjoint_left.mpr
    intro x hx hx'
    exact hne <| P.b0PairOwners (mem_filter.mp (mem_filter.mp he).1).1
      (mem_filter.mp (mem_filter.mp hf).1).1 (mem_erase.mp hx).1
      (mem_of_mem_erase hx) (mem_filter.mp he).2 (mem_of_mem_erase hx') (mem_filter.mp hf).2
  have hg (e : Triple) (he : e ∈ F) : (g e).card = 2 := by
    have hc : e.card = 3 := P.card_each ⟨e,(mem_filter.mp (mem_filter.mp he).1).1⟩
    exact (card_erase_of_mem (mem_filter.mp he).2).trans (by omega)
  have hsubset : F.biUnion g ⊆ c.A.erase a := by
    intro z hz
    obtain ⟨e,he,hze⟩ := mem_biUnion.mp hz
    exact mem_erase.mpr ⟨(mem_erase.mp hze).1,
      P.pureAAASubset c (mem_filter.mp he).1 (mem_of_mem_erase hze)⟩
  have hsum : (F.biUnion g).card = F.card * 2 := by rw [card_biUnion hd,sum_const_nat hg]
  have hEr : (c.A.erase a).card = 6 := by simp [ha,c.card_A]
  have hb := card_le_card hsubset
  rw [hsum,hEr] at hb
  change F.card ≤ 3 ∧ (F.card = 3 → _)
  refine ⟨by omega,?_⟩
  intro hF z hz
  by_cases hza : z = a
  · subst z
    change 0 < F.card
    omega
  · have hU : F.biUnion g = c.A.erase a := eq_of_subset_of_card_le hsubset (by omega)
    obtain ⟨e,he,hze⟩ := mem_biUnion.mp (hU.symm ▸ mem_erase.mpr ⟨hza,hz⟩)
    exact card_pos.mpr ⟨e,mem_filter.mpr ⟨(mem_filter.mp he).1,mem_of_mem_erase hze⟩⟩

private theorem Pack.b0_exists_degree_one_pthree (P : Pack) (c : Cut) (hp : P.p c = 3) :
    ∃ a ∈ c.A, P.pureARow c a = 1 := by
  by_contra H
  have hn1 (a : Point) (ha : a ∈ c.A) : P.pureARow c a ≠ 1 := fun e => H ⟨a,ha,e⟩
  have hsum := P.b0_pureA_sum c
  rw [hp] at hsum
  have hn3 (a : Point) (ha : a ∈ c.A) : P.pureARow c a ≠ 3 := by
    intro h3
    have hh (a' : Point) (ha' : a' ∈ c.A) : 2 ≤ P.pureARow c a' := by
      have hpos := (P.b0_aDegree_le c ha).2 h3 a' ha'
      have h1 := hn1 a' ha'
      omega
    have hf := sum_le_sum hh
    rw [sum_const_nat (fun _ _ => rfl),c.card_A,hsum] at hf
    omega
  have Heq : ∀ a ∈ c.A, P.pureARow c a = if P.pureARow c a = 2 then 2 else 0 := by
    intro a ha
    have hle := (P.b0_aDegree_le c ha).1
    have h1 := hn1 a ha
    have h3 := hn3 a ha
    split <;> omega
  rw [sum_congr rfl Heq,← sum_filter,sum_const_nat (fun _ _ => rfl),hp] at *
  omega

private theorem Pack.b0_col_ge_two (P : Pack) (c : Cut) (hr : P.r c = 0)
    (H : ¬P.B0Target) {a : Point} (ha : a ∈ c.A) (ha1 : P.pureARow c a = 1)
    {w : Point} (hw : w ∈ c.W) : 2 ≤ (P.b0Column c w).card := by
  have hnA := (mem_sdiff.mp hw).2
  have hf := P.r_singleExchange_B0 c hr ha hnA
  obtain ⟨hs,_⟩ := P.b0Column_split c ha hnA
  have hn : ¬(P.r (c.singleExchange ha hnA) = 1 ∨ P.r (c.singleExchange ha hnA) = 2) :=
    fun h => H ⟨_,h⟩
  omega

private theorem Pack.b0_col_two_anchor_high (P : Pack) (c : Cut) (hr : P.r c = 0)
    (H : ¬P.B0Target) (hfull : ∀ a ∈ c.A, 0 < P.pureARow c a)
    {w : Point} (hw : w ∈ c.W) (hw2 : (P.b0Column c w).card = 2)
    {e : Triple} (he : e ∈ P.b0Column c w) {a : Point} (ha : a ∈ c.A) (hae : a ∈ e) :
    2 ≤ P.pureARow c a := by
  have hnA := (mem_sdiff.mp hw).2
  have hpos := hfull a ha
  have hf := P.r_singleExchange_B0 c hr ha hnA
  obtain ⟨hs,hhi⟩ := P.b0Column_split c ha hnA
  have hlow : 0 < ((P.b0Column c w).filter (a ∈ ·)).card :=
    card_pos.mpr ⟨e,mem_filter.mpr ⟨he,hae⟩⟩
  have hn : ¬(P.r (c.singleExchange ha hnA) = 1 ∨ P.r (c.singleExchange ha hnA) = 2) :=
    fun h => H ⟨_,h⟩
  omega

private theorem Pack.b0_count_degTwo (P : Pack) (c : Cut)
    (hf : ∀ w ∈ c.W, 2 ≤ (P.b0Column c w).card) :
    24 ≤ P.h c * 2 + (c.W.filter (fun w => (P.b0Column c w).card = 2)).card := by
  have hb (w : Point) (hw : w ∈ c.W) :
      3 ≤ (P.b0Column c w).card + if (P.b0Column c w).card = 2 then 1 else 0 := by
    have h := hf w hw
    split <;> omega
  have hs := sum_le_sum hb
  rw [sum_const_nat (fun _ _ => rfl),c.card_W,sum_add_distrib,P.b0Column_sum,← sum_filter,
    ← card_eq_sum_ones] at hs
  exact hs

private theorem Pack.b0_aaa_two_loss (P : Pack) (c : Cut) {x z : Point}
    (hxz : x ≠ z) (hc : ∃ T ∈ P.byACard c 3, x ∈ T ∧ z ∈ T) :
    ((P.byACard c 3).filter (fun e => (e ∩ {x,z}).card = 1)).card + 2 =
      P.pureARow c x + P.pureARow c z := by
  let F := P.byACard c 3
  obtain ⟨T,hT,hxT,hzT⟩ := hc
  have hh : F.filter (fun e => x ∈ e ∧ z ∈ e) = {T} := by
    ext e
    simp only [mem_filter,mem_singleton]
    exact ⟨fun ⟨he,hxe,hze⟩ => P.b0PairOwners (mem_filter.mp he).1 (mem_filter.mp hT).1
      hxz hxe hze hxT hzT,fun h => h.symm ▸ ⟨hT,hxT,hzT⟩⟩
  have hd (e : Triple) : (e ∩ {x,z}).card = (if x ∈ e then 1 else 0) + (if z ∈ e then 1 else 0) := by
    by_cases hx : x ∈ e <;> by_cases hz : z ∈ e
    · rw [inter_insert_of_mem hx]
      simp [hx,hz,hxz]
    · rw [inter_insert_of_mem hx]
      simp [hx,hz]
    · rw [inter_insert_of_notMem hx]
      simp [hx,hz]
    · rw [inter_insert_of_notMem hx]
      simp [hx,hz]
  have hS : ∑ e ∈ F, (e ∩ {x,z}).card = P.pureARow c x + P.pureARow c z := by
    simp only [hd,sum_add_distrib]
    rw [← sum_filter,← sum_filter,← card_eq_sum_ones,← card_eq_sum_ones]
    rfl
  have H (e : Triple) : (e ∩ {x,z}).card =
      (if (e ∩ {x,z}).card = 1 then 1 else 0) + (if x ∈ e ∧ z ∈ e then 2 else 0) := by
    rw [hd]
    by_cases hx : x ∈ e <;> by_cases hz : z ∈ e <;> simp [hx,hz]
  rw [sum_congr rfl (fun e _ => H e),sum_add_distrib,← sum_filter,← sum_filter,
    ← card_eq_sum_ones,hh,sum_singleton] at hS
  exact hS

private theorem Pack.b0_sum_columns_subset (P : Pack) (c : Cut) (S : Finset Point) :
    ∑ w ∈ S, (P.b0Column c w).card = ∑ e ∈ P.byACard c 1, (e ∩ S).card := by
  let F := P.byACard c 1
  calc
    ∑ w ∈ S, (P.b0Column c w).card = ∑ w ∈ S, ∑ e ∈ F, if w ∈ e then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro w _
      unfold Pack.b0Column
      rw [card_eq_sum_ones,sum_filter]
    _ = ∑ e ∈ F, ∑ w ∈ S, if w ∈ e then (1 : ℕ) else 0 := sum_comm
    _ = ∑ e ∈ F, (e ∩ S).card := by
      apply sum_congr rfl
      intro e _
      rw [← sum_filter,← card_eq_sum_ones,filter_mem_eq_inter,inter_comm]

private theorem Pack.b0_degree_two_pair_forced (P : Pack) (c : Cut)
    (hr : P.r c = 0) (H : ¬P.B0Target) {X U : Finset Point}
    (hX : X ⊆ c.A) (hU : U ⊆ c.W) (hU2 : U.card = 2) (hX2 : X.card = 2)
    (hAAA : ((P.byACard c 3).filter (fun e => (e ∩ X).card = 1)).card = 2)
    (hanchors : ∀ e ∈ P.byACard c 1, ∀ w ∈ U, w ∈ e → e ∩ c.A ⊆ X) :
    (∃ e ∈ P.byACard c 1, U ⊆ e) ∨ ∃ e ∈ P.byACard c 0, U ⊆ e := by
  by_cases hmark : ∃ e ∈ P.byACard c 1, U ⊆ e
  · exact Or.inl hmark
  · right
    let S := c.A \ X
    have hred : P.retainRed c S U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heM,hs,hu⟩ := mem_filter.mp he
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (e ∩ U).card by omega)
      obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (e ∩ S).card by omega)
      obtain ⟨haw,hax⟩ := mem_inter.mp ha
      obtain ⟨hwa,hwu⟩ := mem_inter.mp hw
      exact (mem_sdiff.mp hax).2 (hanchors e heM w hwu hwa (mem_inter.mpr ⟨haw,(mem_sdiff.mp hax).1⟩))
    have hblue : P.retainBlue c S U = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨heM,_,hu⟩ := mem_filter.mp he
      have heq : e ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hmark ⟨e,heM,heq ▸ inter_subset_left⟩
    have hbal := hX2.trans hU2.symm
    have hn : 0 < (P.retainWWW c U).card := by
      by_contra h
      have heq := P.r_substituteB0 c X U hr hX hU hbal
      change P.r _ = _ + _ + (P.retainRed c S U).card + (P.retainBlue c S U).card at heq
      rw [hAAA,hred,hblue,card_empty] at heq
      exact H ⟨c.substituteB0 X U hX hU hbal,Or.inr (by omega)⟩
    obtain ⟨e,he⟩ := card_pos.mp hn
    obtain ⟨heM,hu⟩ := mem_filter.mp he
    have heq : e ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact ⟨e,heM,heq ▸ inter_subset_left⟩

private theorem Pack.b0_degTwo_pair_budget (P : Pack) (c : Cut) (D : Finset Point) (hDW : D ⊆ c.W)
    (hD : ∀ w ∈ D, (P.b0Column c w).card = 2)
    (hpair : ∀ U ∈ D.powersetCard 2,
      (∃ e ∈ P.byACard c 1, U ⊆ e) ∨ ∃ e ∈ P.byACard c 0, U ⊆ e) :
    D.card.choose 2 ≤ D.card + P.q c * 3 := by
  let F := P.byACard c 1
  let M := (F.filter (fun e => (e ∩ D).card = 2)).image (fun e => e ∩ D)
  let G := P.byACard c 0
  let Q := G.biUnion (powersetCard 2)
  have hsub : D.powersetCard 2 ⊆ M ∪ Q := by
    intro U hU
    obtain ⟨hUD,hU2⟩ := mem_powersetCard.mp hU
    rcases hpair U hU with ⟨e,he,hUE⟩ | ⟨e,he,hUE⟩
    · have hcard : (e ∩ c.W).card = 2 := by
        have ht := c.card_inter_A_add_W e
        have hc : e.card = 3 := P.card_each ⟨e,(mem_filter.mp he).1⟩
        have ha : (e ∩ c.A).card = 1 := (mem_filter.mp he).2
        omega
      have hle : (e ∩ D).card ≤ 2 := by
        rw [← hcard]
        exact card_le_card fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,hDW (mem_inter.mp hx).2⟩
      have hEq : U = e ∩ D := eq_of_subset_of_card_le
        (fun _ hx => mem_inter.mpr ⟨hUE hx,hUD hx⟩) (by omega)
      refine mem_union.mpr (Or.inl (mem_image.mpr ⟨e,mem_filter.mpr ⟨he,?_⟩,hEq.symm⟩))
      rw [← hEq,hU2]
    · exact mem_union.mpr (Or.inr (mem_biUnion.mpr ⟨e,he,mem_powersetCard.mpr ⟨hUE,hU2⟩⟩))
  have hQ := card_biUnion_le_card_mul G (powersetCard 2) 3 (fun e he => by
    have hc : e.card = 3 := P.card_each ⟨e,(mem_filter.mp he).1⟩
    simp [card_powersetCard,hc])
  have hM : M.card ≤ D.card := by
    have hLe := card_image_le (s := F.filter (fun e => (e ∩ D).card = 2)) (f := fun e => e ∩ D)
    have hsum := P.b0_sum_columns_subset c D
    rw [sum_const_nat hD] at hsum
    have hlow (e : Triple) (he : e ∈ F) : (if (e ∩ D).card = 2 then 2 else 0) ≤ (e ∩ D).card := by
      split <;> omega
    have hL := sum_le_sum hlow
    rw [← sum_filter,sum_const_nat (fun _ _ => rfl),← hsum] at hL
    change M.card ≤ (F.filter (fun e => (e ∩ D).card = 2)).card at hLe
    change (F.filter (fun e => (e ∩ D).card = 2)).card * 2 ≤ D.card * 2 at hL
    omega
  have hb := (card_le_card hsub).trans (card_union_le (s := M) (t := Q))
  rw [card_powersetCard] at hb
  exact hb.trans (Nat.add_le_add hM hQ)

private theorem Pack.b0_pthree_share (P : Pack) (c : Cut) (hp : P.p c = 3)
    {x z : Point} (hx : P.pureARow c x = 2) (hz : P.pureARow c z = 2) :
    ∃ e ∈ P.byACard c 3, x ∈ e ∧ z ∈ e := by
  by_contra H
  let F := P.byACard c 3
  have hd : Disjoint (F.filter (x ∈ ·)) (F.filter (z ∈ ·)) := by
    apply disjoint_left.mpr
    intro e he hf
    exact H ⟨e,(mem_filter.mp he).1,(mem_filter.mp he).2,(mem_filter.mp hf).2⟩
  have hle : ((F.filter (x ∈ ·)) ∪ (F.filter (z ∈ ·))).card ≤ F.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  rw [card_union_of_disjoint hd] at hle
  change P.pureARow c x + P.pureARow c z ≤ P.p c at hle
  omega

/-- With three AAA, no single-exchange exit forces full A support and two
high anchor rows. Their degree-two columns exceed the WWW pair budget. -/
theorem Pack.zeroToPositive_of_p_three_B0 (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 3) : P.B0Target := by
  by_contra H
  have ht := P.tally c
  obtain ⟨a,ha,ha1⟩ := P.b0_exists_degree_one_pthree c hp
  have hfull (z : Point) (hz : z ∈ c.A) : 0 < P.pureARow c z := by
    by_contra h
    have hf (w : Point) (hw : w ∈ c.W) := P.b0Column_ge_three c hr H hz ha (by omega) ha1 hw
    have hsum := sum_le_sum hf
    rw [sum_const_nat (fun _ _ => rfl),c.card_W,P.b0Column_sum] at hsum
    omega
  let D := c.W.filter (fun w => (P.b0Column c w).card = 2)
  have hb (w : Point) (hw : w ∈ c.W) := P.b0_col_ge_two c hr H ha ha1 hw
  have hD : 24 ≤ P.h c * 2 + D.card := P.b0_count_degTwo c hb
  have hDsub : D ⊆ c.W := filter_subset _ _
  have hD8 := card_le_card hDsub
  rw [c.card_W] at hD8
  have hH8 : 8 ≤ P.h c := by omega
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < D.card by omega)
  obtain ⟨hwW,hw2⟩ := mem_filter.mp hw
  let J := c.A.filter (fun z => 2 ≤ P.pureARow c z)
  have hAnch (w : Point) (hw : w ∈ D) (e : Triple) (he : e ∈ P.b0Column c w) :
      e ∩ c.A ⊆ J := by
    intro z hz
    obtain ⟨hzw,hzA⟩ := mem_inter.mp hz
    obtain ⟨hwW,hw2⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨hzA,P.b0_col_two_anchor_high c hr H hfull hwW hw2 he hzA hzw⟩
  have hJ2 : 2 ≤ J.card := by
    let M := (P.b0Column c w).biUnion (fun e => e ∩ c.A)
    have hsub : M ⊆ J := by
      intro z hz
      obtain ⟨e,he,hze⟩ := mem_biUnion.mp hz
      exact hAnch w hw e he hze
    exact ((P.b0Column_anchor_support c hwW).trans hw2).symm.le.trans (card_le_card hsub)
  have hbase (z : Point) (hz : z ∈ c.A) : 1 + (if 2 ≤ P.pureARow c z then 1 else 0) ≤ P.pureARow c z := by
    have h := hfull z hz
    split <;> omega
  have hs := sum_le_sum hbase
  rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),c.card_A,← sum_filter,← card_eq_sum_ones,
    P.b0_pureA_sum,hp] at hs
  change 7 * 1 + J.card ≤ 3 * 3 at hs
  obtain ⟨x,z,hxz,hJ⟩ := card_eq_two.mp (show J.card = 2 by omega)
  have hsum : (∑ u ∈ c.A, (1 + (if 2 ≤ P.pureARow c u then 1 else 0))) =
      ∑ u ∈ c.A, P.pureARow c u := by
    rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),c.card_A,← sum_filter,← card_eq_sum_ones,
      P.b0_pureA_sum,hp]
    change 7 * 1 + J.card = 3 * 3
    omega
  have hpoint (j : Point) (hj : j ∈ J) : j ∈ c.A ∧ P.pureARow c j = 2 := by
    obtain ⟨hjA,hj2⟩ := mem_filter.mp hj
    have hp' := (sum_eq_sum_iff_of_le hbase).mp hsum j hjA
    rw [ite_eq_left hj2] at hp'
    exact ⟨hjA,hp'.symm⟩
  have ⟨hxA,hx2⟩ := hpoint x (hJ.symm ▸ (by simp : x ∈ ({x,z} : Finset Point)))
  have ⟨hzA,hz2⟩ := hpoint z (hJ.symm ▸ (by simp : z ∈ ({x,z} : Finset Point)))
  have hJA : J ⊆ c.A := filter_subset _ _
  have hJc : J.card = 2 := by omega
  have hc := P.b0_aaa_two_loss c hxz (P.b0_pthree_share c hp hx2 hz2)
  have hAAA : ((P.byACard c 3).filter (fun e => (e ∩ J).card = 1)).card = 2 := by
    rw [hJ]
    rw [hx2,hz2] at hc
    exact Nat.add_right_cancel hc
  have hpair (U : Finset Point) (hU : U ∈ D.powersetCard 2) := by
    obtain ⟨hUD,hU2⟩ := mem_powersetCard.mp hU
    exact P.b0_degree_two_pair_forced c hr H hJA (hUD.trans hDsub) hU2 hJc hAAA
      (fun e he w hw hwe => hAnch w (hUD hw) e (mem_filter.mpr ⟨he,hwe⟩))
  have hBudget := P.b0_degTwo_pair_budget c D hDsub (fun w hw => (mem_filter.mp hw).2) hpair
  have hd4 : 4 ≤ D.card := by omega
  let d := D.card
  have hdLo : 4 ≤ d := hd4
  have hdHi : d ≤ 8 := hD8
  change d.choose 2 ≤ d + P.q c * 3 at hBudget
  change 24 ≤ P.h c * 2 + d at hD
  interval_cases d <;> simp [Nat.choose] at hBudget <;> omega

#print axioms Pack.zeroToPositive_of_p_three_B0

private theorem Pack.b0_enter_mark_pair (P : Pack) (c : Cut) (hr : P.r c = 0)
    {X : Finset Point} {w v : Point} (hX : X ⊆ c.A) (hX2 : X.card = 2)
    (hw : w ∈ c.W) (hv : v ∈ c.W) (hwv : w ≠ v)
    {m : Triple} (hm : m ∈ P.byACard c 1) (hwm : w ∈ m) (hvm : v ∈ m)
    (hkeep : Disjoint m X) :
    P.r (c.substituteB0 X {w,v} hX (insert_subset_iff.mpr ⟨hw,singleton_subset_iff.mpr hv⟩)
      (hX2.trans (card_pair hwv).symm)) =
      ((P.byACard c 3).filter (fun e => (e ∩ X).card = 1)).card +
      (((P.b0Column c w).erase m).filter (fun e => Disjoint e X)).card +
      (((P.b0Column c v).erase m).filter (fun e => Disjoint e X)).card := by
  let S := c.A \ X
  let U : Finset Point := {w,v}
  let Rw := ((P.b0Column c w).erase m).filter (fun e => Disjoint e X)
  let Rv := ((P.b0Column c v).erase m).filter (fun e => Disjoint e X)
  have hmP := (mem_filter.mp hm).1
  have hmA : (m ∩ c.A).card = 1 := (mem_filter.mp hm).2
  have h2 : U.card = 2 := card_pair hwv
  have hUniq (e : Triple) (he : e ∈ P.triples) (hUe : (e ∩ U).card = 2) : e = m := by
    have heq : e ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact P.b0PairOwners he hmP hwv
      (mem_inter.mp (heq.symm ▸ (show w ∈ U by simp [U]))).1
      (mem_inter.mp (heq.symm ▸ (show v ∈ U by simp [U]))).1 hwm hvm
  have hS (e : Triple) (he : e ∈ P.byACard c 1) : (e ∩ S).card = 1 ↔ Disjoint e X := by
    have heA : (e ∩ c.A).card = 1 := (mem_filter.mp he).2
    have hsub : e ∩ S ⊆ e ∩ c.A := fun _ hx =>
      mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_sdiff.mp (mem_inter.mp hx).2).1⟩
    constructor
    · intro h
      have hE := eq_of_subset_of_card_le hsub (by omega)
      exact disjoint_left.mpr fun _ hx hxX =>
        (mem_sdiff.mp (mem_inter.mp (hE.symm ▸ mem_inter.mpr ⟨hx,hX hxX⟩)).2).2 hxX
    · intro h
      have heq : e ∩ S = e ∩ c.A := le_antisymm hsub fun _ hx =>
        mem_inter.mpr ⟨(mem_inter.mp hx).1,
          mem_sdiff.mpr ⟨(mem_inter.mp hx).2,disjoint_left.mp h (mem_inter.mp hx).1⟩⟩
      rwa [heq]
  have hBlue : P.retainBlue c S U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heM,heS,heU⟩ := mem_filter.mp he
    obtain rfl := hUniq e (mem_filter.mp heM).1 heU
    have hz := (hS e heM).mpr hkeep
    omega
  have hWWW : P.retainWWW c U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨heM,heU⟩ := mem_filter.mp he
    obtain rfl := hUniq e (mem_filter.mp heM).1 heU
    have hh : (e ∩ c.A).card = 0 := (mem_filter.mp heM).2
    omega
  have hne (e : Triple) (he : e ∈ P.triples) (hew : w ∈ e) (hev : v ∈ e) : e = m :=
    P.b0PairOwners he hmP hwv hew hev hwm hvm
  have hR : P.retainRed c S U = Rw ∪ Rv := by
    ext e
    simp only [Pack.retainRed,Rw,Rv,Pack.b0Column,mem_filter,mem_erase,mem_union]
    constructor
    · rintro ⟨he,hES,hEU⟩
      have hneM : e ≠ m := by
        intro h
        subst e
        have hEq : m ∩ U = U := inter_eq_right.mpr
          (insert_subset_iff.mpr ⟨hwm,singleton_subset_iff.mpr hvm⟩)
        rw [hEq] at hEU
        omega
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (e ∩ U).card by omega)
      have hx' : x = w ∨ x = v := by simpa [U] using (mem_inter.mp hx).2
      have hXe := (hS e he).mp hES
      rcases hx' with hx' | hx'
      · exact Or.inl ⟨⟨hneM,he,hx' ▸ (mem_inter.mp hx).1⟩,hXe⟩
      · exact Or.inr ⟨⟨hneM,he,hx' ▸ (mem_inter.mp hx).1⟩,hXe⟩
    · rintro (⟨⟨hem,he,hew⟩,hXe⟩ | ⟨⟨hem,he,hev⟩,hXe⟩)
      · refine ⟨he,(hS e he).mpr hXe,?_⟩
        have hvN : v ∉ e := fun h => hem (hne e (mem_filter.mp he).1 hew h)
        change (e ∩ {w,v}).card = 1
        rw [inter_insert_of_mem hew]
        simp [hvN]
      · refine ⟨he,(hS e he).mpr hXe,?_⟩
        have hwN : w ∉ e := fun h => hem (hne e (mem_filter.mp he).1 h hev)
        change (e ∩ {w,v}).card = 1
        rw [inter_insert_of_notMem hwN]
        simp [hev]
  have hd : Disjoint Rw Rv := disjoint_left.mpr fun e he hf => by
    obtain ⟨hem,hew⟩ := mem_erase.mp (mem_filter.mp he).1
    have hev := mem_of_mem_erase (mem_filter.mp hf).1
    exact hem (hne e (mem_filter.mp (mem_filter.mp hew).1).1 (mem_filter.mp hew).2 (mem_filter.mp hev).2)
  rw [P.r_substituteB0 c X {w,v} hr, hBlue,hWWW,hR,card_union_of_disjoint hd,card_empty]
  change _ + 0 + (Rw.card + Rv.card) + 0 = _ + Rw.card + Rv.card
  omega

private theorem Pack.b0_column_erase_one (P : Pack) (c : Cut) {w : Point} {m : Triple}
    (hm : m ∈ P.b0Column c w) (h2 : (P.b0Column c w).card = 2) :
    ∃ e, (P.b0Column c w).erase m = {e} := by
  apply card_eq_one.mp
  simp [card_erase_of_mem hm,h2]

private theorem Pack.b0_column_erase_zero (P : Pack) (c : Cut) {w : Point} {m : Triple}
    (hm : m ∈ P.b0Column c w) (h1 : (P.b0Column c w).card = 1) :
    (P.b0Column c w).erase m = ∅ := by
  apply card_eq_zero.mp
  simp [card_erase_of_mem hm,h1]

private theorem Pack.b0_mark_disjoint_X (P : Pack) (c : Cut) {m : Triple} {a : Point}
    (hX : X ⊆ c.A) (hm : m ∈ P.byACard c 1) (ha : a ∈ c.A) (ham : a ∈ m)
    (hn : a ∉ X) : Disjoint m X := by
  have hc : (m ∩ c.A).card ≤ 1 := le_of_eq (mem_filter.mp hm).2
  exact disjoint_left.mpr fun y hym hyX => hn ((card_le_one.mp hc a (mem_inter.mpr ⟨ham,ha⟩) y
    (mem_inter.mpr ⟨hym,hX hyX⟩)).symm ▸ hyX)

private theorem Pack.b0_noAAA_at_zero (P : Pack) (c : Cut) {z : Point}
    (hz : P.pureARow c z = 0) {e : Triple} (he : e ∈ P.byACard c 3) : z ∉ e := by
  intro H
  have hn : e ∈ (P.byACard c 3).filter (z ∈ ·) := mem_filter.mpr ⟨he,H⟩
  have h0 : (P.byACard c 3).filter (z ∈ ·) = ∅ := card_eq_zero.mp hz
  rw [h0] at hn
  exact notMem_empty _ hn

private theorem Pack.b0_AAA_zero_pair_loss (P : Pack) (c : Cut) {z a : Point}
    (hz : P.pureARow c z = 0) :
    ((P.byACard c 3).filter (fun e => (e ∩ {z,a}).card = 1)).card = P.pureARow c a := by
  unfold Pack.pureARow
  congr 1
  apply filter_congr
  intro e he
  rw [inter_insert_of_notMem (P.b0_noAAA_at_zero c hz he)]
  by_cases h : a ∈ e <;> simp [h]

private theorem Pack.b0_leaf_has_zero_anchor (P : Pack) (c : Cut) (hr : P.r c = 0)
    (H : ¬P.B0Target) {w z : Point} (hw : w ∈ c.W) (hw1 : (P.b0Column c w).card = 1)
    (hz : z ∈ c.A) (hz0 : P.pureARow c z = 0) {m : Triple} (hm : m ∈ P.b0Column c w) :
    m ∩ c.A = {z} := by
  have hnA := (mem_sdiff.mp hw).2
  have hzm : z ∈ m := by
    by_contra H'
    have h' : ((P.b0Column c w).filter (z ∉ ·)).card = 1 := by
      apply le_antisymm (card_filter_le _ _ |>.trans (le_of_eq hw1))
      exact card_pos.mpr ⟨m,mem_filter.mpr ⟨hm,H'⟩⟩
    have h := P.r_singleExchange_B0 c hr hz hnA
    rw [hz0,h'] at h
    exact H ⟨c.singleExchange hz hnA,Or.inl (by omega)⟩
  exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨hzm,hz⟩))
    (by simpa using le_of_eq (show (m ∩ c.A).card = 1 from (mem_filter.mp (mem_filter.mp hm).1).2))).symm

private theorem Pack.b0_leaf_anchor_not_two (P : Pack) (c : Cut) (hr : P.r c = 0)
    (H : ¬P.B0Target) {w a : Point} (hw : w ∈ c.W) (hw1 : (P.b0Column c w).card = 1)
    {m : Triple} (hm : m ∈ P.b0Column c w) (ha : a ∈ c.A) (ham : a ∈ m) :
    P.pureARow c a ≠ 2 := by
  intro ha2
  have hnA := (mem_sdiff.mp hw).2
  obtain ⟨hs,_⟩ := P.b0Column_split c ha hnA
  have hp' : 0 < ((P.b0Column c w).filter (a ∈ ·)).card := card_pos.mpr ⟨m,mem_filter.mpr ⟨hm,ham⟩⟩
  have hf := P.r_singleExchange_B0 c hr ha hnA
  exact H ⟨c.singleExchange ha hnA,Or.inr (by omega)⟩

private theorem Pack.b0_leaf_lower (P : Pack) (c : Cut)
    (hf : ∀ w ∈ c.W, (P.b0Column c w).card = 1 ∨ 3 ≤ (P.b0Column c w).card) :
    24 ≤ P.h c * 2 + 2 * (c.W.filter (fun w => (P.b0Column c w).card = 1)).card := by
  have hb (w : Point) (hw : w ∈ c.W) :
      3 ≤ (P.b0Column c w).card + if (P.b0Column c w).card = 1 then 2 else 0 := by
    have h := hf w hw
    split <;> omega
  have hs := sum_le_sum hb
  rw [sum_const_nat (fun _ _ => rfl),c.card_W,sum_add_distrib,P.b0Column_sum,← sum_filter,
    sum_const_nat (fun _ _ => rfl)] at hs
  rw [Nat.mul_comm 2]
  exact hs

/-- Four AAA with an unused A row. This case excludes both a marked leaf
pair and the possibility that all unmarked leaf pairs are WWW-owned. -/
theorem Pack.zeroToPositive_of_p_four_Azero_B0 (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 4) {z : Point} (hz : z ∈ c.A)
    (hz0 : P.pureARow c z = 0) : P.B0Target := by
  by_contra H
  have ht := P.tally c
  have hn1 (a : Point) (ha : a ∈ c.A) : P.pureARow c a ≠ 1 := by
    intro h1
    have hs := sum_le_sum (fun w hw => P.b0Column_ge_three c hr H hz ha hz0 h1 hw)
    rw [sum_const_nat (fun _ _ => rfl),c.card_W,P.b0Column_sum] at hs
    omega
  have hn3 (a : Point) (ha : a ∈ c.A) : P.pureARow c a ≠ 3 := by
    intro h3
    have hb := (P.b0_aDegree_le c ha).2 h3 z hz
    omega
  have hdeg (a : Point) (ha : a ∈ c.A) : P.pureARow c a = 0 ∨ P.pureARow c a = 2 := by
    have h1 := hn1 a ha
    have h3 := hn3 a ha
    have hLe := (P.b0_aDegree_le c ha).1
    omega
  obtain ⟨T,hT⟩ := card_pos.mp (show 0 < (P.byACard c 3).card by change 0 < P.p c; omega)
  have hTc : T.card = 3 := P.card_each ⟨T,(mem_filter.mp hT).1⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨a',ha'⟩ := card_pos.mp (show 0 < (T.erase a).card by rw [card_erase_of_mem ha,hTc]; decide)
  obtain ⟨haa',ha'T⟩ := mem_erase.mp ha'
  have haA := P.pureAAASubset c hT ha
  have ha'A := P.pureAAASubset c hT ha'T
  have hA (x : Point) (hx : x ∈ T) : P.pureARow c x = 2 := by
    have hpos : 0 < P.pureARow c x := card_pos.mpr ⟨T,mem_filter.mpr ⟨hT,hx⟩⟩
    exact (hdeg x (P.pureAAASubset c hT hx)).resolve_left (by omega)
  have ha2 := hA a ha
  have ha'2 := hA a' ha'T
  have hza : z ≠ a := fun h => P.b0_noAAA_at_zero c hz0 hT (h.symm ▸ ha)
  have hza' : z ≠ a' := fun h => P.b0_noAAA_at_zero c hz0 hT (h.symm ▸ ha'T)
  have hcol (w : Point) (hw : w ∈ c.W) : (P.b0Column c w).card = 1 ∨ 3 ≤ (P.b0Column c w).card := by
    have hwnA := (mem_sdiff.mp hw).2
    have fA := P.r_singleExchange_B0 c hr haA hwnA
    have f0 := P.r_singleExchange_B0 c hr hz hwnA
    obtain ⟨hsA,_⟩ := P.b0Column_split c haA hwnA
    obtain ⟨hs0,h0⟩ := P.b0Column_split c hz hwnA
    have hnA : ¬(P.r (c.singleExchange haA hwnA) = 1 ∨ P.r (c.singleExchange haA hwnA) = 2) := fun h => H ⟨_,h⟩
    have hNZ : ¬(P.r (c.singleExchange hz hwnA) = 1 ∨ P.r (c.singleExchange hz hwnA) = 2) := fun h => H ⟨_,h⟩
    omega
  let L := c.W.filter (fun w => (P.b0Column c w).card = 1)
  have hLW : L ⊆ c.W := filter_subset _ _
  have hL := P.b0_leaf_lower c hcol
  change 24 ≤ P.h c * 2 + 2 * L.card at hL
  have hL8 := card_le_card hLW
  rw [c.card_W] at hL8
  have hexcl {e : Triple} (he : e ∈ P.byACard c 1) {w v : Point} (hw : w ∈ L) (hv : v ∈ L)
      (hwv : w ≠ v) (hew : w ∈ e) (hev : v ∈ e) : False := by
    obtain ⟨hwW,hw1⟩ := mem_filter.mp hw
    obtain ⟨hvW,hv1⟩ := mem_filter.mp hv
    have hwm : e ∈ P.b0Column c w := mem_filter.mpr ⟨he,hew⟩
    have hvm : e ∈ P.b0Column c v := mem_filter.mpr ⟨he,hev⟩
    have hmA := P.b0_leaf_has_zero_anchor c hr H hwW hw1 hz hz0 hwm
    have hzm := (mem_inter.mp (hmA.symm ▸ mem_singleton_self z)).1
    let X : Finset Point := {a,a'}
    have hX : X ⊆ c.A := insert_subset_iff.mpr ⟨haA,singleton_subset_iff.mpr ha'A⟩
    have hX2 : X.card = 2 := card_pair haa'.symm
    have hkeep := P.b0_mark_disjoint_X c hX he hz hzm (by simp [X,hza,hza'])
    have heq := P.b0_enter_mark_pair c hr hX hX2 hwW hvW hwv he hew hev hkeep
    rw [P.b0_column_erase_zero c hwm hw1,P.b0_column_erase_zero c hvm hv1,filter_empty,card_empty] at heq
    have hc := P.b0_aaa_two_loss c haa'.symm ⟨T,hT,ha,ha'T⟩
    change ((P.byACard c 3).filter (fun e => (e ∩ X).card = 1)).card + 2 = _ at hc
    rw [ha2,ha'2] at hc
    exact H ⟨_,Or.inr (heq.trans (by omega))⟩
  let Q := (P.byACard c 0).biUnion (powersetCard 2)
  have hsub : L.powersetCard 2 ⊆ Q := by
    intro U hU
    obtain ⟨hUL,hU2⟩ := mem_powersetCard.mp hU
    let X : Finset Point := {z,a}
    have hX : X ⊆ c.A := insert_subset_iff.mpr ⟨hz,singleton_subset_iff.mpr haA⟩
    have hX2 : X.card = 2 := card_pair hza
    have hAAA : ((P.byACard c 3).filter (fun e => (e ∩ X).card = 1)).card = 2 :=
      (P.b0_AAA_zero_pair_loss c hz0).trans ha2
    have hanchor (e : Triple) (he : e ∈ P.byACard c 1) (w : Point) (hw : w ∈ U) (hwe : w ∈ e) :
        e ∩ c.A ⊆ X := by
      obtain ⟨hwW,hw1⟩ := mem_filter.mp (hUL hw)
      rw [P.b0_leaf_has_zero_anchor c hr H hwW hw1 hz hz0 (mem_filter.mpr ⟨he,hwe⟩)]
      simp [X]
    rcases P.b0_degree_two_pair_forced c hr H hX (hUL.trans hLW) hU2 hX2 hAAA hanchor with
      ⟨e,he,heu⟩ | ⟨e,he,heu⟩
    · obtain ⟨w,v,hwv,rfl⟩ := card_eq_two.mp hU2
      exact (hexcl he (hUL (by simp)) (hUL (by simp)) hwv (heu (by simp)) (heu (by simp))).elim
    · exact mem_biUnion.mpr ⟨e,he,mem_powersetCard.mpr ⟨heu,hU2⟩⟩
  have hQ := card_biUnion_le_card_mul (P.byACard c 0) (powersetCard 2) 3 (fun e he => by
    have hc : e.card = 3 := P.card_each ⟨e,(mem_filter.mp he).1⟩
    simp [card_powersetCard,hc])
  have hBudget := (card_le_card hsub).trans hQ
  rw [card_powersetCard] at hBudget
  let ℓ := L.card
  have hLo : 3 ≤ ℓ := by change 3 ≤ L.card; omega
  have hHi : ℓ ≤ 8 := hL8
  change ℓ.choose 2 ≤ P.q c * 3 at hBudget
  change 24 ≤ P.h c * 2 + 2 * ℓ at hL
  interval_cases ℓ <;> simp only [Nat.choose] at hBudget <;> omega

#print axioms Pack.zeroToPositive_of_p_four_Azero_B0

private def Pack.b0ANeighbors (P : Pack) (c : Cut) (a : Point) : Finset Point :=
  ((P.byACard c 3).filter (a ∈ ·)).biUnion fun e => e.erase a

private theorem Pack.b0ANeighbors_spec (P : Pack) (c : Cut) (a y : Point) :
    y ∈ P.b0ANeighbors c a ↔ y ≠ a ∧ ∃ e ∈ P.byACard c 3, a ∈ e ∧ y ∈ e := by
  simp only [Pack.b0ANeighbors,mem_biUnion,mem_filter,mem_erase]
  constructor
  · rintro ⟨e,⟨he,ha⟩,hne,hy⟩
    exact ⟨hne,e,he,ha,hy⟩
  · rintro ⟨hne,e,he,ha,hy⟩
    exact ⟨e,⟨he,ha⟩,hne,hy⟩

private theorem Pack.b0ANeighbors_card (P : Pack) (c : Cut) (a : Point) :
    (P.b0ANeighbors c a).card = P.pureARow c a * 2 := by
  let F := (P.byACard c 3).filter (a ∈ ·)
  have hd : (↑F : Set Triple).PairwiseDisjoint (fun e => e.erase a) := by
    intro e he f hf hne
    change e ∈ F at he
    change f ∈ F at hf
    exact disjoint_left.mpr fun x hx hx' => hne <|
      P.b0PairOwners (mem_filter.mp (mem_filter.mp he).1).1 (mem_filter.mp (mem_filter.mp hf).1).1
        (mem_erase.mp hx).1 (mem_of_mem_erase hx) (mem_filter.mp he).2
        (mem_of_mem_erase hx') (mem_filter.mp hf).2
  change (F.biUnion _).card = F.card * 2
  rw [card_biUnion hd]
  exact sum_const_nat fun e he => by
    rw [card_erase_of_mem (mem_filter.mp he).2, P.card_each ⟨e,(mem_filter.mp (mem_filter.mp he).1).1⟩]

private theorem Pack.b0ANeighbors_subset (P : Pack) (c : Cut) (a : Point) :
    P.b0ANeighbors c a ⊆ c.A.erase a := by
  intro y hy
  obtain ⟨hne,e,he,_,hye⟩ := (P.b0ANeighbors_spec c a y).mp hy
  exact mem_erase.mpr ⟨hne,P.pureAAASubset c he hye⟩

private theorem Pack.b0ANeighbors_center (P : Pack) (c : Cut) {a : Point}
    (ha : a ∈ c.A) (h3 : P.pureARow c a = 3) : P.b0ANeighbors c a = c.A.erase a := by
  apply eq_of_subset_of_card_le (P.b0ANeighbors_subset c a)
  rw [P.b0ANeighbors_card,h3,card_erase_of_mem ha,c.card_A]

private theorem Pack.b0_distinct_centers_not_pfour (P : Pack) (c : Cut) (hp : P.p c = 4)
    {a z : Point} (haz : a ≠ z) (ha3 : P.pureARow c a = 3) (hz3 : P.pureARow c z = 3) : False := by
  let F := P.byACard c 3
  let G := F.filter (a ∈ ·)
  let H := F.filter (z ∈ ·)
  have hI : (G ∩ H).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨heG,heH⟩ := mem_inter.mp he
    obtain ⟨hfG,hfH⟩ := mem_inter.mp hf
    exact P.b0PairOwners (mem_filter.mp (mem_filter.mp heG).1).1
      (mem_filter.mp (mem_filter.mp hfG).1).1 haz (mem_filter.mp heG).2 (mem_filter.mp heH).2
      (mem_filter.mp hfG).2 (mem_filter.mp hfH).2
  have hsub : G ∪ H ⊆ F := union_subset (filter_subset _ _) (filter_subset _ _)
  have hu := card_le_card hsub
  have hs := card_union_add_card_inter G H
  change G.card = 3 at ha3
  change H.card = 3 at hz3
  change F.card = 4 at hp
  omega

private theorem Pack.b0_unique_after_erase (P : Pack) (c : Cut) {a : Point}
    (h2 : P.pureARow c a = 2) {T e f : Triple}
    (hT : T ∈ P.byACard c 3) (haT : a ∈ T)
    (he : e ∈ P.byACard c 3) (hae : a ∈ e) (heT : e ≠ T)
    (hf : f ∈ P.byACard c 3) (haf : a ∈ f) (hfT : f ≠ T) : e = f := by
  let F := (P.byACard c 3).filter (a ∈ ·)
  have hM : T ∈ F := mem_filter.mpr ⟨hT,haT⟩
  have hc : (F.erase T).card ≤ 1 := by
    rw [card_erase_of_mem hM]
    change P.pureARow c a - 1 ≤ 1
    omega
  exact card_le_one.mp hc e (mem_erase.mpr ⟨heT,mem_filter.mpr ⟨he,hae⟩⟩)
    f (mem_erase.mpr ⟨hfT,mem_filter.mpr ⟨hf,haf⟩⟩)

private theorem Pack.b0_exists_otherAAA (P : Pack) (c : Cut) {a : Point}
    (h2 : P.pureARow c a = 2) {T : Triple} (hT : T ∈ P.byACard c 3) (haT : a ∈ T) :
    ∃ e ∈ P.byACard c 3, a ∈ e ∧ e ≠ T := by
  let F := (P.byACard c 3).filter (a ∈ ·)
  have hM : T ∈ F := mem_filter.mpr ⟨hT,haT⟩
  have hc : 0 < (F.erase T).card := by
    rw [card_erase_of_mem hM]
    change 0 < P.pureARow c a - 1
    omega
  obtain ⟨e,he⟩ := card_pos.mp hc
  exact ⟨e,(mem_filter.mp (mem_of_mem_erase he)).1,(mem_filter.mp (mem_of_mem_erase he)).2,
    (mem_erase.mp he).1⟩

private theorem Pack.b0_center_four_nice (P : Pack) (c : Cut) (hp : P.p c = 4)
    (hfull : ∀ a ∈ c.A, 0 < P.pureARow c a) {o i : Point} (ho : o ∈ c.A)
    (ho3 : P.pureARow c o = 3) (hi : i ∈ c.A) (hio : i ≠ o) (hi2 : P.pureARow c i = 2) :
    ∃ l ∈ c.A, P.pureARow c l = 1 ∧ l ≠ i ∧ ∃ e ∈ P.byACard c 3, i ∈ e ∧ l ∈ e := by
  have hiN : i ∈ P.b0ANeighbors c o := by
    rw [P.b0ANeighbors_center c ho ho3]
    exact mem_erase.mpr ⟨hio,hi⟩
  obtain ⟨_,T,hT,hoT,hiT⟩ := (P.b0ANeighbors_spec c o i).mp hiN
  have hTC : T.card = 3 := P.card_each ⟨T,(mem_filter.mp hT).1⟩
  have hsub : ({o,i} : Triple) ⊆ T := insert_subset_iff.mpr ⟨hoT,singleton_subset_iff.mpr hiT⟩
  have hdiff : 0 < (T \ {o,i}).card := by
    rw [card_sdiff_of_subset hsub,hTC,card_pair hio.symm]
    decide
  obtain ⟨l,hl⟩ := card_pos.mp hdiff
  obtain ⟨hlT,hlN⟩ := mem_sdiff.mp hl
  have hloi : l ≠ o ∧ l ≠ i := by simpa using hlN
  have hlA := P.pureAAASubset c hT hlT
  obtain ⟨U,hU,hiU,hUT⟩ := P.b0_exists_otherAAA c hi2 hT hiT
  have hoU : o ∉ U := fun h => hUT (P.b0PairOwners (mem_filter.mp hU).1 (mem_filter.mp hT).1
    hio hiU h hiT hoT)
  let F := P.byACard c 3
  let N := F.filter (o ∉ ·)
  have hN : N.card ≤ 1 := by
    have hs := card_filter_add_card_filter_not (s := F) (o ∈ ·)
    change P.pureARow c o + N.card = P.p c at hs
    omega
  have hl1 : P.pureARow c l = 1 := by
    have hx := (P.b0_aDegree_le c hlA).1
    have hn3 : P.pureARow c l ≠ 3 := fun h => P.b0_distinct_centers_not_pfour c hp hloi.1 h ho3
    have hp' := hfull l hlA
    by_contra hnot
    have h2 : P.pureARow c l = 2 := by omega
    obtain ⟨V,hV,hlV,hVT⟩ := P.b0_exists_otherAAA c h2 hT hlT
    have hoV : o ∉ V := fun h => hVT (P.b0PairOwners (mem_filter.mp hV).1 (mem_filter.mp hT).1
      hloi.1 hlV h hlT hoT)
    have hEq : U = V := card_le_one.mp hN U (mem_filter.mpr ⟨hU,hoU⟩) V (mem_filter.mpr ⟨hV,hoV⟩)
    exact hUT (P.b0PairOwners (mem_filter.mp hU).1 (mem_filter.mp hT).1
      hloi.2.symm hiU (hEq.symm ▸ hlV) hiT hlT)
  exact ⟨l,hlA,hl1,hloi.2,T,hT,hiT,hlT⟩

private def Pack.b0Nice (P : Pack) (c : Cut) (i : Point) : Prop :=
  P.pureARow c i = 2 ∧ ∃ l ∈ P.b0ANeighbors c i, P.pureARow c l = 1

private theorem Pack.b0_nocenter_bad_neighbors (P : Pack) (c : Cut) (hp : P.p c = 4)
    (hfull : ∀ a ∈ c.A, 0 < P.pureARow c a)
    (hno : ∀ a ∈ c.A, P.pureARow c a ≤ 2) {i : Point} (hi : i ∈ c.A)
    (hi2 : P.pureARow c i = 2) (hbad : ¬P.b0Nice c i) :
    P.b0ANeighbors c i = (c.A.filter (fun a => P.pureARow c a = 2)).erase i := by
  let J := c.A.filter (fun a => P.pureARow c a = 2)
  have hbase (a : Point) (ha : a ∈ c.A) :
      P.pureARow c a = 1 + (if P.pureARow c a = 2 then 1 else 0) := by
    have h1 := hfull a ha
    have h2 := hno a ha
    split <;> omega
  have hs := P.b0_pureA_sum c
  rw [sum_congr rfl hbase,sum_add_distrib,sum_const_nat (fun _ _ => rfl),c.card_A,
    ← sum_filter,← card_eq_sum_ones,hp] at hs
  change 7 * 1 + J.card = 4 * 3 at hs
  have hiJ : i ∈ J := mem_filter.mpr ⟨hi,hi2⟩
  have hsub : P.b0ANeighbors c i ⊆ J.erase i := by
    intro a ha
    obtain ⟨hne,haA⟩ := mem_erase.mp (P.b0ANeighbors_subset c i ha)
    have h1 := hfull a haA
    have h2 := hno a haA
    have hn : P.pureARow c a ≠ 1 := fun h => hbad ⟨hi2,a,ha,h⟩
    exact mem_erase.mpr ⟨hne,mem_filter.mpr ⟨haA,by omega⟩⟩
  apply eq_of_subset_of_card_le hsub
  rw [card_erase_of_mem hiJ,P.b0ANeighbors_card,hi2]
  omega

private theorem Pack.b0_nocenter_bad_unique (P : Pack) (c : Cut) (hp : P.p c = 4)
    (hfull : ∀ a ∈ c.A, 0 < P.pureARow c a)
    (hno : ∀ a ∈ c.A, P.pureARow c a ≤ 2) {i j : Point} (hi : i ∈ c.A) (hj : j ∈ c.A)
    (hi2 : P.pureARow c i = 2) (hj2 : P.pureARow c j = 2)
    (hiB : ¬P.b0Nice c i) (hjB : ¬P.b0Nice c j) : i = j := by
  by_contra hij
  let J := c.A.filter (fun a => P.pureARow c a = 2)
  have hiN : P.b0ANeighbors c i = J.erase i := P.b0_nocenter_bad_neighbors c hp hfull hno hi hi2 hiB
  have hjN : P.b0ANeighbors c j = J.erase j := P.b0_nocenter_bad_neighbors c hp hfull hno hj hj2 hjB
  have hjI : j ∈ P.b0ANeighbors c i := by
    rw [hiN]
    exact mem_erase.mpr ⟨(Ne.symm hij),mem_filter.mpr ⟨hj,hj2⟩⟩
  obtain ⟨_,T,hT,hiT,hjT⟩ := (P.b0ANeighbors_spec c i j).mp hjI
  obtain ⟨E,hE,hiE,hET⟩ := P.b0_exists_otherAAA c hi2 hT hiT
  have hEC : E.card = 3 := P.card_each ⟨E,(mem_filter.mp hE).1⟩
  have hE2 : (E.erase i).card = 2 := by rw [card_erase_of_mem hiE,hEC]
  obtain ⟨u,v,huv,hEuv⟩ := card_eq_two.mp hE2
  have hU : u ∈ E.erase i := hEuv.symm ▸ (by simp : u ∈ ({u,v} : Finset Point))
  have hV : v ∈ E.erase i := hEuv.symm ▸ (by simp : v ∈ ({u,v} : Finset Point))
  have hEN (x : Point) (hx : x ∈ E.erase i) : x ∉ T := fun h => hET <|
    P.b0PairOwners (mem_filter.mp hE).1 (mem_filter.mp hT).1 (mem_erase.mp hx).1
      (mem_of_mem_erase hx) hiE h hiT
  have hEJ (x : Point) (hx : x ∈ E.erase i) : x ∈ P.b0ANeighbors c j := by
    have hxi : x ∈ P.b0ANeighbors c i := (P.b0ANeighbors_spec c i x).mpr
      ⟨(mem_erase.mp hx).1,E,hE,hiE,mem_of_mem_erase hx⟩
    rw [hiN] at hxi
    rw [hjN]
    exact mem_erase.mpr ⟨fun h => hEN x hx (h.symm ▸ hjT),mem_of_mem_erase hxi⟩
  obtain ⟨_,U,hUM,hjU,huU⟩ := (P.b0ANeighbors_spec c j u).mp (hEJ u hU)
  obtain ⟨_,V,hVM,hjV,hvV⟩ := (P.b0ANeighbors_spec c j v).mp (hEJ v hV)
  have hUT : U ≠ T := fun h => hEN u hU (h ▸ huU)
  have hVT : V ≠ T := fun h => hEN v hV (h ▸ hvV)
  have hEq : U = V := P.b0_unique_after_erase c hj2 hT hjT hUM hjU hUT hVM hjV hVT
  have hEU : E = U := P.b0PairOwners (mem_filter.mp hE).1 (mem_filter.mp hUM).1 huv
    (mem_of_mem_erase hU) (mem_of_mem_erase hV) huU (hEq.symm ▸ hvV)
  exact hEN j (mem_erase.mpr ⟨(Ne.symm hij),hEU.symm ▸ hjU⟩) hjT

private theorem Pack.b0_four_bad_rows (P : Pack) (c : Cut) (hp : P.p c = 4)
    (hfull : ∀ a ∈ c.A, 0 < P.pureARow c a) {i j x : Point}
    (hi : i ∈ c.A) (hj : j ∈ c.A) (hi2 : 2 ≤ P.pureARow c i) (hj2 : 2 ≤ P.pureARow c j)
    (hiB : ¬P.b0Nice c i) (hjB : ¬P.b0Nice c j) :
    i = j ∧ ∃ l ∈ P.b0ANeighbors c i,
      l ≠ x ∧ P.pureARow c i + P.pureARow c l = 4 := by
  by_cases H : ∃ o ∈ c.A, P.pureARow c o = 3
  · obtain ⟨o,ho,ho3⟩ := H
    have hcenter (a : Point) (ha : a ∈ c.A) (ha2 : 2 ≤ P.pureARow c a)
        (haB : ¬P.b0Nice c a) : a = o := by
      by_contra hne
      have hle := (P.b0_aDegree_le c ha).1
      have hn : P.pureARow c a ≠ 3 := fun h => P.b0_distinct_centers_not_pfour c hp hne h ho3
      have h2 : P.pureARow c a = 2 := by omega
      obtain ⟨l,_,hl1,hla,T,hT,haT,hlT⟩ := P.b0_center_four_nice c hp hfull ho ho3 ha hne h2
      exact haB ⟨h2,l,(P.b0ANeighbors_spec c a l).mpr ⟨hla,T,hT,haT,hlT⟩,hl1⟩
    have hiO := hcenter i hi hi2 hiB
    have hjO := hcenter j hj hj2 hjB
    refine ⟨hiO.trans hjO.symm,?_⟩
    have hl (a : Point) (ha : a ∈ c.A) := hfull a ha
    -- Two degree-one rows are not required: at least two exist by the
    -- degree sum. Hence one can avoid the specified retained mark anchor.
    let L := c.A.filter (fun a => P.pureARow c a = 1)
    have hineq (a : Point) (ha : a ∈ c.A) :
        2 ≤ P.pureARow c a + if P.pureARow c a = 1 then 1 else 0 := by
      have h := hl a ha
      split <;> omega
    have hsum := sum_le_sum hineq
    rw [sum_const_nat (fun _ _ => rfl),c.card_A,sum_add_distrib,P.b0_pureA_sum,hp,
      ← sum_filter,← card_eq_sum_ones] at hsum
    change 7 * 2 ≤ 4 * 3 + L.card at hsum
    have hpL : 0 < (L.erase x).card := by
      by_cases hx : x ∈ L
      · rw [card_erase_of_mem hx]
        omega
      · rw [erase_eq_of_notMem hx]
        omega
    obtain ⟨l,hl⟩ := card_pos.mp hpL
    obtain ⟨hlx,hlL⟩ := mem_erase.mp hl
    obtain ⟨hlA,hl1⟩ := mem_filter.mp hlL
    have hio3 : P.pureARow c i = 3 := hiO.symm ▸ ho3
    refine ⟨l,?_,hlx,by omega⟩
    rw [P.b0ANeighbors_center c hi hio3]
    exact mem_erase.mpr ⟨fun h => by rw [h] at hl1; omega,hlA⟩
  · have hno (a : Point) (ha : a ∈ c.A) : P.pureARow c a ≤ 2 := by
      have h := (P.b0_aDegree_le c ha).1
      have hh : P.pureARow c a ≠ 3 := fun h => H ⟨a,ha,h⟩
      omega
    have hI : P.pureARow c i = 2 := by have h := hno i hi; omega
    have hJ : P.pureARow c j = 2 := by have h := hno j hj; omega
    refine ⟨P.b0_nocenter_bad_unique c hp hfull hno hi hj hI hJ hiB hjB,?_⟩
    let N := P.b0ANeighbors c i
    have hc : N.card = 4 := by rw [show N.card = _ from P.b0ANeighbors_card c i,hI]
    have hne : 0 < (N.erase x).card := by
      by_cases hx : x ∈ N
      · rw [card_erase_of_mem hx,hc]
        decide
      · rw [erase_eq_of_notMem hx,hc]
        decide
    obtain ⟨l,hl⟩ := card_pos.mp hne
    obtain ⟨hlx,hlN⟩ := mem_erase.mp hl
    have hNs := P.b0_nocenter_bad_neighbors c hp hfull hno hi hI hiB
    change l ∈ P.b0ANeighbors c i at hlN
    have hlJ := hNs ▸ hlN
    have hl2 : P.pureARow c l = 2 := (mem_filter.mp (mem_of_mem_erase hlJ)).2
    exact ⟨l,hlN,hlx,by omega⟩

private theorem Pack.b0_four_degTwo_mark_exits (P : Pack) (c : Cut) (hr : P.r c = 0)
    (hp : P.p c = 4) (H : ¬P.B0Target) (hfull : ∀ a ∈ c.A, 0 < P.pureARow c a)
    {w v : Point} (hw : w ∈ c.W) (hv : v ∈ c.W) (hwv : w ≠ v)
    (hw2 : (P.b0Column c w).card = 2) (hv2 : (P.b0Column c v).card = 2)
    {m : Triple} (hm : m ∈ P.byACard c 1) (hwm : w ∈ m) (hvm : v ∈ m) : False := by
  have hmw : m ∈ P.b0Column c w := mem_filter.mpr ⟨hm,hwm⟩
  have hmv : m ∈ P.b0Column c v := mem_filter.mpr ⟨hm,hvm⟩
  obtain ⟨e,he⟩ := P.b0_column_erase_one c hmw hw2
  obtain ⟨f,hf⟩ := P.b0_column_erase_one c hmv hv2
  have hew := mem_erase.mp (he.symm ▸ mem_singleton_self e)
  have hfv := mem_erase.mp (hf.symm ▸ mem_singleton_self f)
  have heM := (mem_filter.mp hew.2).1
  have hfM := (mem_filter.mp hfv.2).1
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (m ∩ c.A).card = 1 from (mem_filter.mp hm).2)
  obtain ⟨i,hi⟩ := card_eq_one.mp (show (e ∩ c.A).card = 1 from (mem_filter.mp heM).2)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (f ∩ c.A).card = 1 from (mem_filter.mp hfM).2)
  obtain ⟨hxm,hxA⟩ := mem_inter.mp (hx.symm ▸ mem_singleton_self x)
  obtain ⟨hie,hiA⟩ := mem_inter.mp (hi.symm ▸ mem_singleton_self i)
  obtain ⟨hjf,hjA⟩ := mem_inter.mp (hj.symm ▸ mem_singleton_self j)
  have hix : i ≠ x := by
    intro h
    subst x
    exact hew.1 (P.b0PairOwners (mem_filter.mp heM).1 (mem_filter.mp hm).1
      (fun h : i = w => (mem_sdiff.mp hw).2 (h ▸ hiA)) hie (mem_filter.mp hew.2).2 hxm hwm)
  have hjx : j ≠ x := by
    intro h
    subst x
    exact hfv.1 (P.b0PairOwners (mem_filter.mp hfM).1 (mem_filter.mp hm).1
      (fun h : j = v => (mem_sdiff.mp hv).2 (h ▸ hjA)) hjf (mem_filter.mp hfv.2).2 hxm hvm)
  have hxi := P.b0_col_two_anchor_high c hr H hfull hw hw2 hmw hxA hxm
  have hii := P.b0_col_two_anchor_high c hr H hfull hw hw2 hew.2 hiA hie
  have hjj := P.b0_col_two_anchor_high c hr H hfull hv hv2 hfv.2 hjA hjf
  have hs (a l : Point) (ha : a ∈ c.A) (hla : l ∈ P.b0ANeighbors c a)
      (ha' : a ≠ x) (hl' : l ≠ x) : ∃ d : Cut,
        P.r d + 2 = P.pureARow c a + P.pureARow c l +
          (if Disjoint e ({a,l} : Finset Point) then 1 else 0) +
          (if Disjoint f ({a,l} : Finset Point) then 1 else 0) := by
    obtain ⟨hla',T,hT,haT,hlT⟩ := (P.b0ANeighbors_spec c a l).mp hla
    let X : Finset Point := {a,l}
    have hlA := P.pureAAASubset c hT hlT
    have hX : X ⊆ c.A := insert_subset_iff.mpr ⟨ha,singleton_subset_iff.mpr hlA⟩
    have hX2 : X.card = 2 := card_pair hla'.symm
    have hn : x ∉ X := by simp [X,ha'.symm,hl'.symm]
    have hkeep := P.b0_mark_disjoint_X c hX hm hxA hxm hn
    have heq := P.b0_enter_mark_pair c hr hX hX2 hw hv hwv hm hwm hvm hkeep
    have hC := P.b0_aaa_two_loss c hla'.symm ⟨T,hT,haT,hlT⟩
    rw [he,hf] at heq
    rw [filter_singleton,filter_singleton] at heq
    have hcd (g : Triple) : (if Disjoint g X then ({g} : Finset Triple) else ∅).card =
        (if Disjoint g X then 1 else 0) := by split <;> simp
    rw [hcd,hcd] at heq
    refine ⟨c.substituteB0 X {w,v} hX (insert_subset_iff.mpr ⟨hw,singleton_subset_iff.mpr hv⟩)
      (hX2.trans (card_pair hwv).symm),?_⟩
    rw [heq]
    change _ + _ + _ + 2 = P.pureARow c a + P.pureARow c l +
      (if Disjoint e X then 1 else 0) + (if Disjoint f X then 1 else 0)
    change ((P.byACard c 3).filter (fun e => (e ∩ X).card = 1)).card + 2 = _ at hC
    omega
  by_cases hiN : P.b0Nice c i
  · obtain ⟨hi2,l,hlN,hl1⟩ := hiN
    have hlx : l ≠ x := fun hx => by rw [hx] at hl1; omega
    obtain ⟨d,hd⟩ := hs i l hiA hlN hix hlx
    have hn : ¬ Disjoint e ({i,l} : Finset Point) := fun h => disjoint_left.mp h hie (by simp)
    rw [hi2,hl1,ite_eq_right hn] at hd
    split at hd <;> exact H ⟨d,by omega⟩
  by_cases hjN : P.b0Nice c j
  · obtain ⟨hj2,l,hlN,hl1⟩ := hjN
    have hlx : l ≠ x := fun hx => by rw [hx] at hl1; omega
    obtain ⟨d,hd⟩ := hs j l hjA hlN hjx hlx
    have hn : ¬ Disjoint f ({j,l} : Finset Point) := fun h => disjoint_left.mp h hjf (by simp)
    rw [hj2,hl1,ite_eq_right hn] at hd
    split at hd <;> exact H ⟨d,by omega⟩
  obtain ⟨hij,l,hlN,hlx,hl4⟩ := P.b0_four_bad_rows c hp hfull hiA hjA hii hjj hiN hjN
  obtain ⟨d,hd⟩ := hs i l hiA hlN hix hlx
  have hNe : ¬ Disjoint e ({i,l} : Finset Point) := fun h => disjoint_left.mp h hie (by simp)
  have hNf : ¬ Disjoint f ({i,l} : Finset Point) := fun h => disjoint_left.mp h (hij.symm ▸ hjf) (by simp)
  rw [ite_eq_right hNe,ite_eq_right hNf,hl4] at hd
  exact H ⟨d,Or.inr (by omega)⟩

/-- Four AAA with full A support. A marked pair between two degree-two
columns would admit an exit, but the degree budget forces such a pair. -/
theorem Pack.zeroToPositive_of_p_four_Afull_B0 (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 4) (hfull : ∀ a ∈ c.A, 0 < P.pureARow c a) : P.B0Target := by
  by_contra H
  have ht := P.tally c
  have h1 : ∃ a ∈ c.A, P.pureARow c a = 1 := by
    by_contra h
    have hh (a : Point) (ha : a ∈ c.A) : 2 ≤ P.pureARow c a := by
      have hpos := hfull a ha
      have hn1 : P.pureARow c a ≠ 1 := fun h' => h ⟨a,ha,h'⟩
      omega
    have hsum := sum_le_sum hh
    rw [sum_const_nat (fun _ _ => rfl),c.card_A,P.b0_pureA_sum,hp] at hsum
    omega
  obtain ⟨a,ha,ha1⟩ := h1
  let D := c.W.filter (fun w => (P.b0Column c w).card = 2)
  have hb (w : Point) (hw : w ∈ c.W) := P.b0_col_ge_two c hr H ha ha1 hw
  have hD : 24 ≤ P.h c * 2 + D.card := P.b0_count_degTwo c hb
  have hM (e : Triple) (he : e ∈ P.byACard c 1) : (e ∩ D).card ≤ 1 := by
    apply card_le_one.mpr
    intro w hw v hv
    by_contra hn
    obtain ⟨hwM,hwD⟩ := mem_inter.mp hw
    obtain ⟨hvM,hvD⟩ := mem_inter.mp hv
    obtain ⟨hwW,hw2⟩ := mem_filter.mp hwD
    obtain ⟨hvW,hv2⟩ := mem_filter.mp hvD
    exact P.b0_four_degTwo_mark_exits c hr hp H hfull hwW hvW hn hw2 hv2 he hwM hvM
  have hc := sum_le_sum hM
  rw [← P.b0_sum_columns_subset,sum_const_nat (fun w hw => (mem_filter.mp hw).2),
    sum_const_nat (fun _ _ => rfl)] at hc
  change D.card * 2 ≤ P.h c * 1 at hc
  omega

/-- The entire p=4 slice, without a premise on h or q. -/
theorem Pack.zeroToPositive_of_p_four_B0 (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 4) : P.B0Target := by
  by_cases hfull : ∀ a ∈ c.A, 0 < P.pureARow c a
  · exact P.zeroToPositive_of_p_four_Afull_B0 c hr hp hfull
  · push Not at hfull
    obtain ⟨a,ha,h⟩ := hfull
    exact P.zeroToPositive_of_p_four_Azero_B0 c hr hp ha (by omega)

#print axioms Pack.zeroToPositive_of_p_four_Afull_B0
#print axioms Pack.zeroToPositive_of_p_four_B0

private theorem Pack.b0_pfive_degrees (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 5) (hh : P.h c ≤ 7) (H : ¬P.B0Target) :
    ∃ o ∈ c.A, P.pureARow c o = 3 ∧ ∀ a ∈ c.A, a ≠ o → P.pureARow c a = 2 := by
  have hc : ∃ o ∈ c.A, P.pureARow c o = 3 := by
    by_contra hn
    have hle (o : Point) (ho : o ∈ c.A) : P.pureARow c o ≤ 2 := by
      have h := (P.b0_aDegree_le c ho).1
      have hnot : P.pureARow c o ≠ 3 := fun h => hn ⟨o,ho,h⟩
      omega
    have hs := sum_le_sum hle
    rw [sum_const_nat (fun _ _ => rfl),c.card_A,P.b0_pureA_sum,hp] at hs
    omega
  obtain ⟨o,ho,ho3⟩ := hc
  have hfull := (P.b0_aDegree_le c ho).2 ho3
  have hn1 (a : Point) (ha : a ∈ c.A) : P.pureARow c a ≠ 1 := by
    intro h1
    have hle (w : Point) (hw : w ∈ c.W) := P.b0_col_ge_two c hr H ha h1 hw
    have hs := sum_le_sum hle
    rw [sum_const_nat (fun _ _ => rfl),c.card_W,P.b0Column_sum] at hs
    omega
  have hle (a : Point) (ha : a ∈ c.A) : 2 + (if a = o then 1 else 0) ≤ P.pureARow c a := by
    have h1 := hfull a ha
    have hn := hn1 a ha
    split
    next h => rw [h,ho3]
    next => omega
  have hEq : c.A.filter (· = o) = {o} := by
    ext a
    simp only [mem_filter,mem_singleton]
    exact ⟨And.right,fun h => ⟨h.symm ▸ ho,h⟩⟩
  have hsum : (∑ a ∈ c.A, (2 + (if a = o then 1 else 0))) = ∑ a ∈ c.A, P.pureARow c a := by
    rw [sum_add_distrib,sum_const_nat (fun _ _ => rfl),c.card_A,← sum_filter,hEq,sum_singleton,
      P.b0_pureA_sum,hp]
  refine ⟨o,ho,ho3,?_⟩
  intro a ha hne
  have heq := (sum_eq_sum_iff_of_le hle).mp hsum a ha
  simpa [hne] using heq.symm

private theorem Pack.b0_pfive_avoidcenter_near (P : Pack) (c : Cut)
    {o i : Point} (ho : o ∈ c.A) (ho3 : P.pureARow c o = 3)
    (hi : i ∈ c.A) (hio : i ≠ o) (hi2 : P.pureARow c i = 2) :
    ∃ l ∈ P.b0ANeighbors c i, l ≠ o := by
  have hiN : i ∈ P.b0ANeighbors c o := by
    rw [P.b0ANeighbors_center c ho ho3]
    exact mem_erase.mpr ⟨hio,hi⟩
  obtain ⟨_,T,hT,hoT,hiT⟩ := (P.b0ANeighbors_spec c o i).mp hiN
  obtain ⟨U,hU,hiU,hUT⟩ := P.b0_exists_otherAAA c hi2 hT hiT
  have hoU : o ∉ U := fun h => hUT (P.b0PairOwners (mem_filter.mp hU).1 (mem_filter.mp hT).1
    hio hiU h hiT hoT)
  have hc : U.card = 3 := P.card_each ⟨U,(mem_filter.mp hU).1⟩
  have hpos : 0 < (U.erase i).card := by rw [card_erase_of_mem hiU,hc]; decide
  obtain ⟨l,hl⟩ := card_pos.mp hpos
  obtain ⟨hli,hlU⟩ := mem_erase.mp hl
  exact ⟨l,(P.b0ANeighbors_spec c i l).mpr ⟨hli,U,hU,hiU,hlU⟩,fun h => hoU (h ▸ hlU)⟩

private theorem Pack.b0_pfive_nonempty_cols (P : Pack) (c : Cut) (hr : P.r c = 0)
    (H : ¬P.B0Target) {i : Point} (hi : i ∈ c.A) (hi2 : P.pureARow c i = 2) :
    ∀ w ∈ c.W, 0 < (P.b0Column c w).card := by
  intro w hw
  by_contra hf
  have hnA := (mem_sdiff.mp hw).2
  obtain ⟨hS,_⟩ := P.b0Column_split c hi hnA
  have heq := P.r_singleExchange_B0 c hr hi hnA
  exact H ⟨c.singleExchange hi hnA,Or.inr (by omega)⟩

private theorem Pack.b0_pfive_leaf_neighbor_high (P : Pack) (c : Cut)
    (hr : P.r c = 0) (H : ¬P.B0Target) {o : Point}
    (ho : o ∈ c.A) (ho3 : P.pureARow c o = 3)
    (h2 : ∀ i ∈ c.A, i ≠ o → P.pureARow c i = 2)
    {w v : Point} (hw : w ∈ c.W) (hv : v ∈ c.W) (hwv : w ≠ v)
    (hw1 : (P.b0Column c w).card = 1) (hvpos : 0 < (P.b0Column c v).card)
    {m : Triple} (hm : m ∈ P.byACard c 1) (hwm : w ∈ m) (hvm : v ∈ m) :
    o ∈ m ∧ 3 ≤ (P.b0Column c v).card := by
  have hmw : m ∈ P.b0Column c w := mem_filter.mpr ⟨hm,hwm⟩
  have hmv : m ∈ P.b0Column c v := mem_filter.mpr ⟨hm,hvm⟩
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (m ∩ c.A).card = 1 from (mem_filter.mp hm).2)
  obtain ⟨ham,haA⟩ := mem_inter.mp (ha.symm ▸ mem_singleton_self a)
  have hao : a = o := by
    by_contra h
    exact P.b0_leaf_anchor_not_two c hr H hw hw1 hmw haA ham (h2 a haA h)
  have hom : o ∈ m := hao ▸ ham
  refine ⟨hom,?_⟩
  have hroot : 0 < (c.A.erase o).card := by simp [card_erase_of_mem ho,c.card_A]
  have hexit (i l : Point) (hi : i ∈ c.A) (hio : i ≠ o)
      (hl : l ∈ P.b0ANeighbors c i) (hlo : l ≠ o)
      (hzero : (((P.b0Column c v).erase m).filter (fun e => Disjoint e ({i,l} : Finset Point))).card = 0) : False := by
    obtain ⟨hli,T,hT,hiT,hlT⟩ := (P.b0ANeighbors_spec c i l).mp hl
    have hlA := P.pureAAASubset c hT hlT
    let X : Finset Point := {i,l}
    have hX : X ⊆ c.A := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hlA⟩
    have hX2 : X.card = 2 := card_pair hli.symm
    have hkeep := P.b0_mark_disjoint_X c hX hm ho hom (by simp [X,hio.symm,hlo.symm])
    have hC := P.b0_aaa_two_loss c hli.symm ⟨T,hT,hiT,hlT⟩
    have heq := P.b0_enter_mark_pair c hr hX hX2 hw hv hwv hm hwm hvm hkeep
    rw [P.b0_column_erase_zero c hmw hw1,filter_empty,card_empty,hzero] at heq
    rw [h2 i hi hio,h2 l hlA hlo] at hC
    change ((P.byACard c 3).filter (fun e => (e ∩ X).card = 1)).card + 2 = _ at hC
    exact H ⟨_,Or.inr (heq.trans (by omega))⟩
  rcases (show (P.b0Column c v).card = 1 ∨ (P.b0Column c v).card = 2 ∨
    3 ≤ (P.b0Column c v).card by omega) with hv1 | hv2 | hv3
  · obtain ⟨i,hi⟩ := card_pos.mp hroot
    obtain ⟨hio,hiA⟩ := mem_erase.mp hi
    obtain ⟨l,hl,hlo⟩ := P.b0_pfive_avoidcenter_near c ho ho3 hiA hio (h2 i hiA hio)
    exact (hexit i l hiA hio hl hlo (by rw [P.b0_column_erase_zero c hmv hv1,filter_empty,card_empty])).elim
  · obtain ⟨e,he⟩ := P.b0_column_erase_one c hmv hv2
    obtain ⟨hem,hev⟩ := mem_erase.mp (he.symm ▸ mem_singleton_self e)
    have heM := (mem_filter.mp hev).1
    obtain ⟨i,hi⟩ := card_eq_one.mp (show (e ∩ c.A).card = 1 from (mem_filter.mp heM).2)
    obtain ⟨hie,hiA⟩ := mem_inter.mp (hi.symm ▸ mem_singleton_self i)
    have hio : i ≠ o := by
      intro h
      subst i
      exact hem (P.b0PairOwners (mem_filter.mp heM).1 (mem_filter.mp hm).1
        (fun h : o = v => (mem_sdiff.mp hv).2 (h ▸ ho)) hie (mem_filter.mp hev).2 hom hvm)
    obtain ⟨l,hl,hlo⟩ := P.b0_pfive_avoidcenter_near c ho ho3 hiA hio (h2 i hiA hio)
    have hnd : ¬ Disjoint e ({i,l} : Finset Point) := fun h => disjoint_left.mp h hie (by simp)
    exact (hexit i l hiA hio hl hlo (by rw [he,filter_singleton,ite_eq_right hnd,card_empty])).elim
  · exact hv3

/-- For p=5 and h≤7, failure of a one- or two-exchange exit forces every
leaf to point to a distinct degree-at-least-three column, contradicting
the total number of mark incidences. This excludes p=5,h=8 by hypothesis. -/
theorem Pack.zeroToPositive_of_p_five_h_le_seven_B0 (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 5) (hh : P.h c ≤ 7) : P.B0Target := by
  by_contra H
  obtain ⟨o,ho,ho3,h2⟩ := P.b0_pfive_degrees c hr hp hh H
  have hoC : 0 < (c.A.erase o).card := by simp [card_erase_of_mem ho,c.card_A]
  obtain ⟨i,hi⟩ := card_pos.mp hoC
  obtain ⟨hio,hiA⟩ := mem_erase.mp hi
  have hV := P.b0_pfive_nonempty_cols c hr H hiA (h2 i hiA hio)
  let L := c.W.filter (fun w => (P.b0Column c w).card = 1)
  let D := c.W.filter (fun w => 3 ≤ (P.b0Column c w).card)
  have hnext (w : Point) (hw : w ∈ L) : ∃ v ∈ D, ∃ m ∈ P.byACard c 1,
      o ∈ m ∧ m ∩ c.W = {w,v} ∧ w ≠ v := by
    obtain ⟨hwW,hw1⟩ := mem_filter.mp hw
    obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (P.b0Column c w).card by omega)
    obtain ⟨hmM,hwM⟩ := mem_filter.mp hm
    have hsum := c.card_inter_A_add_W m
    have hM : m.card = 3 := P.card_each ⟨m,(mem_filter.mp hmM).1⟩
    have hmA : (m ∩ c.A).card = 1 := (mem_filter.mp hmM).2
    have hmW : (m ∩ c.W).card = 2 := by omega
    have hpos : 0 < ((m ∩ c.W).erase w).card := by
      rw [card_erase_of_mem (mem_inter.mpr ⟨hwM,hwW⟩),hmW]
      decide
    obtain ⟨v,hv⟩ := card_pos.mp hpos
    obtain ⟨hvw,hvmw⟩ := mem_erase.mp hv
    obtain ⟨hvm,hvW⟩ := mem_inter.mp hvmw
    obtain ⟨hom,hv3⟩ := P.b0_pfive_leaf_neighbor_high c hr H ho ho3 h2 hwW hvW hvw.symm hw1 (hV v hvW)
      hmM hwM hvm
    have hEq : ({w,v} : Finset Point) = m ∩ c.W := eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨mem_inter.mpr ⟨hwM,hwW⟩,singleton_subset_iff.mpr hvmw⟩)
      (by rw [hmW,card_pair hvw.symm])
    exact ⟨v,mem_filter.mpr ⟨hvW,hv3⟩,m,hmM,hom,hEq.symm,hvw.symm⟩
  classical
  let f (a : Point) := if h : a ∈ L then (hnext a h).choose else a
  have hf (a : Point) (ha : a ∈ L) : f a ∈ D ∧ ∃ m ∈ P.byACard c 1,
      o ∈ m ∧ m ∩ c.W = {a,f a} ∧ a ≠ f a := by
    simpa [f,ha] using (hnext a ha).choose_spec
  have hLD : L.card ≤ D.card := by
    apply card_le_card_of_injOn f (fun a ha => (hf a ha).1)
    intro a ha b hb hab
    obtain ⟨_,e,he,hoe,heW,haf⟩ := hf a ha
    obtain ⟨_,g,hg,hog,hgW,hbf⟩ := hf b hb
    have hav : f a ∈ e ∩ c.W := heW.symm ▸ (by simp : f a ∈ ({a,f a} : Finset Point))
    have hbv : f a ∈ g ∩ c.W := hgW.symm ▸ (by simp [hab] : f a ∈ ({b,f b} : Finset Point))
    have hEq := P.b0PairOwners (mem_filter.mp he).1 (mem_filter.mp hg).1
      (fun h : o = f a => (mem_sdiff.mp (mem_inter.mp hav).2).2 (h ▸ ho))
      hoe (mem_inter.mp hav).1 hog (mem_inter.mp hbv).1
    have heq : ({a,f a} : Finset Point) = {b,f a} := by rw [← heW,hEq,hgW,hab]
    have haM : a ∈ ({b,f a} : Finset Point) := heq ▸ (by simp : a ∈ ({a,f a} : Finset Point))
    exact (mem_insert.mp haM).resolve_right (fun h => haf (mem_singleton.mp h))
  have hle (w : Point) (hw : w ∈ c.W) :
      2 + (if 3 ≤ (P.b0Column c w).card then 1 else 0) ≤
      (P.b0Column c w).card + (if (P.b0Column c w).card = 1 then 1 else 0) := by
    have h := hV w hw
    split <;> split <;> omega
  have hs := sum_le_sum hle
  rw [sum_add_distrib,sum_add_distrib,sum_const_nat (fun _ _ => rfl),c.card_W,P.b0Column_sum,
    ← sum_filter,← sum_filter,← card_eq_sum_ones,← card_eq_sum_ones] at hs
  change 8 * 2 + D.card ≤ P.h c * 2 + L.card at hs
  omega

/-- Exact type of `B0AnalyticRemainder.lowPHighH` and
`B0AfterHighP.lowPHighH`. No premise on a normalized pack or cut. -/
theorem Pack.zeroToPositive_lowPHighH_B0 (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hh : 5 ≤ P.h c) (hp : P.p c ≤ 4 ∨ P.p c = 5 ∧ P.h c ≤ 7) :
    P.B0Target := by
  rcases hp with hp | ⟨hp,hh7⟩
  · have hs : P.p c = 0 ∨ P.p c = 1 ∨ P.p c = 2 ∨ P.p c = 3 ∨ P.p c = 4 := by omega
    rcases hs with hp0 | hp1 | hp2 | hp3 | hp4
    · exact P.zeroToPositive_of_p_zero_highH_B0 c hr hp0 hh
    · exact P.zeroToPositive_of_p_one_B0 c hr hp1
    · exact P.zeroToPositive_of_p_two_B0 c hr hp2
    · exact P.zeroToPositive_of_p_three_B0 c hr hp3
    · exact P.zeroToPositive_of_p_four_B0 c hr hp4
  · exact P.zeroToPositive_of_p_five_h_le_seven_B0 c hr hp hh7

#print axioms Pack.zeroToPositive_of_p_five_h_le_seven_B0
#print axioms Pack.zeroToPositive_lowPHighH_B0

end EFLF3.WeakCut
