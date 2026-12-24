module

public import EFLF3.WeakCut.Z0D3IGraph

@[expose] public section

namespace EFLF3.WeakCut

open Finset BigOperators

private lemma Pack.overlap_one_bound (P : Pack) {T X : Triple}
    (hT : T ∈ P.triples) (hX : X ∈ P.triples) (hne : X ≠ T) : (X ∩ T).card ≤ 1 :=
  P.linear ⟨X,hX⟩ ⟨T,hT⟩ (fun h => hne (congrArg Subtype.val h))

private lemma Pack.overlap_near_indicator (P : Pack) {T X : Triple}
    (hT : T ∈ P.triples) (hX : X ∈ P.triples) (hne : X ≠ T) :
    (X ∩ T).card = if X ∈ P.near T then 1 else 0 := by
  have hn := P.overlap_one_bound hT hX hne
  by_cases h : X ∈ P.near T
  · rw [ite_eq_left h]
    have hpos := card_pos.mpr (mem_filter.mp h).2.2
    omega
  · rw [ite_eq_right h]
    exact card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp (fun hh => h (mem_filter.mpr ⟨hX,hne,hh⟩)))

private lemma union_overlap_card (T U X : Triple) :
    (X ∩ (T ∪ U)).card + (X ∩ (T ∩ U)).card = (X ∩ T).card + (X ∩ U).card := by
  have h := card_union_add_card_inter (X ∩ T) (X ∩ U)
  have he : (X ∩ T) ∩ (X ∩ U) = X ∩ (T ∩ U) := by
    ext x
    simp only [mem_inter]
    tauto
  rw [he, ← inter_union_distrib_left] at h
  exact h

private lemma Pack.baseHits_three_union_ge (P : Pack) {T U : Triple}
    (hT : T ∈ P.triples) (hU : U ∈ P.triples) (hne : T ≠ U) :
    2 ≤ (P.baseHits (T ∪ U) 3).card := by
  have hh : {T,U} ⊆ P.baseHits (T ∪ U) 3 := by
    apply insert_subset
    · exact mem_filter.mpr ⟨hT,by rw [inter_eq_left.mpr subset_union_left,P.triple_card hT]⟩
    · apply singleton_subset_iff.mpr
      exact mem_filter.mpr ⟨hU,by rw [inter_eq_left.mpr subset_union_right,P.triple_card hU]⟩
  simpa [hne] using card_le_card hh

private lemma Pack.baseHits_two_of_far (P : Pack) {T U : Triple}
    (hT : T ∈ P.triples) (hU : U ∈ P.far T) :
    (P.baseHits (T ∪ U) 2).card = P.bridges T U := by
  unfold Pack.bridges
  congr 1
  ext X
  have hUt := (mem_filter.mp hU).1
  by_cases hXT : X = T
  · subst X
    simp [Pack.baseHits,Pack.near,P.triple_card hT]
  by_cases hXU : X = U
  · subst X
    simp [Pack.baseHits,Pack.near,P.triple_card hUt]
  by_cases hx : X ∈ P.triples
  · have h := union_overlap_card T U X
    rw [disjoint_iff_inter_eq_empty.mp (mem_filter.mp hU).2.symm, inter_empty, card_empty,
      Nat.add_zero, P.overlap_near_indicator hT hx hXT, P.overlap_near_indicator hUt hx hXU] at h
    simp only [Pack.baseHits, mem_filter, hx, true_and, mem_inter, h]
    by_cases h1 : X ∈ P.near T <;> by_cases h2 : X ∈ P.near U <;> simp [h1,h2]
  · simp [Pack.baseHits,Pack.near,hx]

lemma Pack.cut_of_far_with_third (P : Pack) {T U V : Triple}
    (hT : T ∈ P.triples) (hU : U ∈ P.far T) (hV : V ∈ P.far T ∩ P.far U)
    (hb : P.bridges T U ≤ 1) : ∃ c : Cut, P.aawCount c ≤ 2 := by
  have hUt := (mem_filter.mp hU).1
  have hdis := (mem_filter.mp hU).2.symm
  have hne : T ≠ U := by
    intro h
    subst U
    have ht : T.Nonempty := card_pos.mp (by rw [P.triple_card hT]; decide)
    exact ht.ne_empty (disjoint_self.mp hdis)
  apply P.cut_of_six_base (T ∪ U)
  · rw [card_union_of_disjoint hdis, P.triple_card hT, P.triple_card hUt]
  · apply card_pos.mpr
    obtain ⟨hv1,hv2⟩ := mem_inter.mp hV
    refine ⟨V,mem_filter.mpr ⟨(mem_filter.mp hv1).1,?_⟩⟩
    have h := disjoint_union_right.mpr ⟨(mem_filter.mp hv1).2,(mem_filter.mp hv2).2⟩
    rw [disjoint_iff_inter_eq_empty.mp h,card_empty]
  · rwa [P.baseHits_two_of_far hT hU]
  · exact P.baseHits_three_union_ge hT hUt hne

private lemma Pack.both_mates_card (P : Pack) {T U : Triple} {v : Point}
    (hT : T ∈ P.triples) (hU : U ∈ P.triples) (hvT : v ∈ T) (hvU : v ∈ U)
    (hne : T ≠ U) (hd : P.degree v = 3) :
    (((P.triples.erase T).erase U).filter (v ∈ ·)).card = 1 := by
  have heq : ((P.triples.erase T).erase U).filter (v ∈ ·) = ((P.star v).erase T).erase U := by
    ext X
    simp [Pack.star]
    tauto
  rw [heq, card_erase_of_mem, card_erase_of_mem]
  · change P.degree v - 1 - 1 = 1
    omega
  · exact mem_filter.mpr ⟨hT,hvT⟩
  · exact mem_erase.mpr ⟨hne.symm,mem_filter.mpr ⟨hU,hvU⟩⟩

private lemma Pack.union_inter_singleton (P : Pack) {T U : Triple} {v : Point}
    (hT : T ∈ P.triples) (hU : U ∈ P.triples) (hvT : v ∈ T) (hvU : v ∈ U)
    (hne : T ≠ U) : T ∩ U = {v} := by
  symm
  apply eq_of_subset_of_card_le
  · exact singleton_subset_iff.mpr (mem_inter.mpr ⟨hvT,hvU⟩)
  · simpa using P.overlap_one_bound hU hT hne

private lemma inter_singleton_card (X : Triple) (v : Point) :
    (X ∩ {v}).card = if v ∈ X then 1 else 0 := by
  by_cases hv : v ∈ X
  · rw [inter_eq_right.mpr (singleton_subset_iff.mpr hv),card_singleton, ite_eq_left hv]
  · rw [ite_eq_right hv, card_eq_zero]
    ext x
    simp only [mem_inter,mem_singleton,notMem_empty,iff_false]
    rintro ⟨hx,rfl⟩
    exact hv hx

private lemma Pack.common_partition (P : Pack) {T U : Triple} {v : Point}
    (hT : T ∈ P.triples) (hU : U ∈ P.triples) (hvT : v ∈ T) (hvU : v ∈ U)
    (hne : T ≠ U) (hd : P.degree v = 3) :
    (P.baseHits (T ∪ U) 2).card + 1 = P.bridges T U := by
  let F := (P.triples.erase T).erase U
  let K := F.filter (v ∈ ·)
  let B := P.baseHits (T ∪ U) 2
  have hI := P.union_inter_singleton hT hU hvT hvU hne
  have hK : K.card = 1 := P.both_mates_card hT hU hvT hvU hne hd
  have hcover : B ∪ K = P.near T ∩ P.near U := by
    ext X
    by_cases hXT : X = T
    · subst X
      simp [B,K,F,Pack.baseHits,Pack.near,P.triple_card hT]
    by_cases hXU : X = U
    · subst X
      simp [B,K,F,Pack.baseHits,Pack.near,P.triple_card hU]
    by_cases hx : X ∈ P.triples
    · have h := union_overlap_card T U X
      rw [hI, inter_singleton_card, P.overlap_near_indicator hT hx hXT,
        P.overlap_near_indicator hU hx hXU] at h
      have hv (hvX : v ∈ X) : X ∈ P.near T ∧ X ∈ P.near U :=
        ⟨P.mates_in_near hvT (P.mem_mates.mpr ⟨hx,hXT,hvX⟩),
          P.mates_in_near hvU (P.mem_mates.mpr ⟨hx,hXU,hvX⟩)⟩
      by_cases hVX : v ∈ X
      · simp [B,K,F,Pack.baseHits,hx,hXT,hXU,hVX,(hv hVX).1,(hv hVX).2]
      · rw [ite_eq_right hVX, Nat.add_zero] at h
        simp only [B,K,Pack.baseHits,mem_union,mem_filter,hx,hVX,
          true_and,and_false,or_false,mem_inter,h]
        by_cases h1 : X ∈ P.near T <;> by_cases h2 : X ∈ P.near U <;> simp [h1,h2]
    · simp [B,K,F,Pack.baseHits,Pack.near,hx]
  have hdis : Disjoint B K := by
    apply disjoint_left.mpr
    intro X hb hk
    have h2 := (mem_filter.mp hb).2
    obtain ⟨hF,hv⟩ := mem_filter.mp hk
    obtain ⟨hXU,hF'⟩ := mem_erase.mp hF
    obtain ⟨hXT,hx⟩ := mem_erase.mp hF'
    have h := union_overlap_card T U X
    rw [hI, inter_singleton_card, ite_eq_left hv, h2] at h
    have h1 := P.overlap_one_bound hT hx hXT
    have h2' := P.overlap_one_bound hU hx hXU
    omega
  change B.card + 1 = (P.near T ∩ P.near U).card
  rw [← hcover,card_union_of_disjoint hdis,hK]

private lemma Pack.sum_baseHit_pair (P : Pack) {T U : Triple} {v : Point}
    (hT : T ∈ P.triples) (hU : U ∈ P.triples) (hvT : v ∈ T) (hvU : v ∈ U)
    (hne : T ≠ U) (hd : P.degree v = 3) :
    (P.baseHits (T ∪ U) 1).card + 2*(P.baseHits (T ∪ U) 2).card + 3 =
      P.iDegree T + P.iDegree U := by
  let S := T ∪ U
  let F := (P.triples.erase T).erase U
  have hI := P.union_inter_singleton hT hU hvT hvU hne
  have hK : (F.filter (v ∈ ·)).card = 1 := P.both_mates_card hT hU hvT hvU hne hd
  have hnTU : U ∈ P.near T := P.mates_in_near hvT (P.mem_mates.mpr ⟨hU,hne.symm,hvU⟩)
  have hnUT : T ∈ P.near U := P.near_symm hT hnTU
  have hN1 : F.filter (· ∈ P.near T) = (P.near T).erase U := by
    ext X
    simp [F, Pack.near]
    tauto
  have hN2 : F.filter (· ∈ P.near U) = (P.near U).erase T := by
    ext X
    simp [F, Pack.near]
    tauto
  have hFh : ∀ X ∈ F, (X ∩ S).card + (if v ∈ X then 1 else 0) =
      (if X ∈ P.near T then 1 else 0) + (if X ∈ P.near U then 1 else 0) := by
    intro X hX
    obtain ⟨hXU,hF'⟩ := mem_erase.mp hX
    obtain ⟨hXT,hx⟩ := mem_erase.mp hF'
    have h := union_overlap_card T U X
    rwa [hI, inter_singleton_card, P.overlap_near_indicator hT hx hXT,
      P.overlap_near_indicator hU hx hXU] at h
  have hs := sum_congr rfl hFh
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, ← sum_filter] at hs
  simp only [sum_const, nsmul_eq_mul, mul_one, hK, hN1, hN2, card_erase_of_mem hnTU,
    card_erase_of_mem hnUT] at hs
  have hsum' := P.baseHits_weight S (fun j => if j ≤ 2 then j else 0)
  have hFbound (X : Triple) (hX : X ∈ F) : (X ∩ S).card ≤ 2 := by
    have hh := hFh X hX
    split at hh <;> split at hh <;> split at hh <;> omega
  have heq : (∑ X ∈ P.triples, if (X ∩ S).card ≤ 2 then (X ∩ S).card else 0) =
      ∑ X ∈ F, (X ∩ S).card := by
    rw [← sum_filter]
    have hh : P.triples.filter (fun X => (X ∩ S).card ≤ 2) = F := by
      ext X
      by_cases hXT : X = T
      · subst X
        simp [F,S,P.triple_card hT]
      by_cases hXU : X = U
      · subst X
        simp [F,S,P.triple_card hU]
      simp only [mem_filter]
      constructor
      · intro h
        exact mem_erase.mpr ⟨hXU,mem_erase.mpr ⟨hXT,h.1⟩⟩
      · intro h
        exact ⟨(mem_erase.mp (mem_erase.mp h).2).2,hFbound X h⟩
    rw [hh]
  rw [heq] at hsum'
  simp [sum_range_succ] at hsum'
  rw [hsum'] at hs
  norm_cast at hs
  have h1 : 1 ≤ (P.near T).card := card_pos.mpr ⟨U,hnTU⟩
  have h2 : 1 ≤ (P.near U).card := card_pos.mpr ⟨T,hnUT⟩
  unfold Pack.iDegree
  change (P.baseHits S 1).card + 2*(P.baseHits S 2).card + 3 = _
  omega

lemma Pack.cut_of_near_degree_three (P : Pack) {T U : Triple} {v : Point}
    (hT : T ∈ P.triples) (hU : U ∈ P.mates T v) (hvT : v ∈ T)
    (hd : P.degree v = 3) (hsum : P.iDegree T + P.iDegree U ≤ 10)
    (hb : P.bridges T U ≤ 2) : ∃ c : Cut, P.aawCount c ≤ 2 := by
  obtain ⟨hUt,hne,hvU⟩ := P.mem_mates.mp hU
  have hI := P.union_inter_singleton hT hUt hvT hvU hne.symm
  have h := card_union_add_card_inter T U
  rw [P.triple_card hT,P.triple_card hUt,hI,card_singleton] at h
  have hh := P.common_partition hT hUt hvT hvU hne.symm hd
  have hhh := P.sum_baseHit_pair hT hUt hvT hvU hne.symm hd
  exact P.cut_of_five_base (T ∪ U) (by omega) (by omega) (by omega)
    (P.baseHits_three_union_ge hT hUt hne.symm)

end EFLF3.WeakCut
