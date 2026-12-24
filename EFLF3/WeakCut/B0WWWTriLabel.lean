module

public import EFLF3.WeakCut.B0PSevenCheckpoint
public import EFLF3.WeakCut.B0WWWTriThird

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- Normalize three pair-linear WWW on eight points. First pin an
intersecting pair using the previous two-WWW labeling. A small kernel
checked relabeling then chooses one of four types for the third WWW. -/
theorem Pack.label_three_WWW (P : Pack) (c : Cut) (hq : P.q c = 3) :
    ∃ (i : Fin 8 ↪ Point) (s : Fin 4), (univ : B0SmallSet).map i = c.W ∧
      (WWWTriStd s).map (Finset.mapEmbedding i).toEmbedding = P.byACard c 0 := by
  classical
  let Q := P.byACard c 0
  obtain ⟨T,hT,V,hV,hTV,hTVI⟩ := P.exists_WWW_meet c (by omega)
  have h3 (e : Triple) (he : e ∈ Q) : e.card = 3 := P.card_each ⟨e,(mem_filter.mp he).1⟩
  have hQ : Q.card = 3 := hq
  have hQ₁ : (Q \ {T,V}).card = 1 := by
    rw [card_sdiff_of_subset (insert_subset_iff.mpr ⟨hT,singleton_subset_iff.mpr hV⟩),hQ,card_pair hTV]
  obtain ⟨Z,hZ⟩ := card_eq_one.mp hQ₁
  have hzQ : Z ∈ Q \ {T,V} := hZ.symm ▸ mem_singleton_self Z
  obtain ⟨hZQ,hZne⟩ := mem_sdiff.mp hzQ
  have hZT : Z ≠ T := fun h => hZne (h.symm ▸ mem_insert_self _ _)
  have hZV : Z ≠ V := fun h => hZne (h.symm ▸ mem_insert_of_mem (mem_singleton_self V))
  have hQe : Q = {Z,T,V} := by
    ext e
    constructor
    · intro he
      by_cases he' : e ∈ ({T,V} : Finset Triple)
      · exact mem_insert_of_mem he'
      · have hD : e ∈ Q \ {T,V} := mem_sdiff.mpr ⟨he,he'⟩
        rw [hZ] at hD
        exact mem_insert.mpr (Or.inl (mem_singleton.mp hD))
    · intro he
      simp only [mem_insert,mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> assumption
  let L : B0SmallSet := {0,1,2}
  let M : B0SmallSet := {0,3,4}
  let M' : B0SmallSet := {3,4,5}
  obtain ⟨i,touch,hi,hP⟩ := B0_label_two_WWW c.card_W (P.WWW_subset_W c hT) (P.WWW_subset_W c hV)
    (h3 T hT) (h3 V hV) (P.card_inter_le_one_of_byACard c hT hV hTV)
  let F := (Finset.mapEmbedding i).toEmbedding
  have hTouch : touch = true := by
    cases touch
    · change ({L,M'} : B0SmallFamily).map F = {T,V} at hP
      rw [map_insert,map_singleton] at hP
      change ({L.map i,M'.map i} : Finset Triple) = {T,V} at hP
      have hT' : T = L.map i ∨ T = M'.map i := by
        have H : T ∈ ({L.map i,M'.map i} : Finset Triple) := hP.symm ▸ mem_insert_self _ _
        simpa using H
      have hV' : V = L.map i ∨ V = M'.map i := by
        have H : V ∈ ({L.map i,M'.map i} : Finset Triple) := hP.symm ▸ mem_insert_of_mem (mem_singleton_self V)
        simpa using H
      have hD : (L.map i ∩ M'.map i).card = 0 := by
        rw [← map_inter,card_map]
        decide
      exfalso
      rcases hT' with H₁ | H₁ <;> rcases hV' with H₂ | H₂
      · exact hTV (H₁.trans H₂.symm)
      · rw [H₁,H₂,inter_comm,hD] at hTVI
        exact Nat.zero_ne_one hTVI
      · rw [H₁,H₂,hD] at hTVI
        exact Nat.zero_ne_one hTVI
      · exact hTV (H₁.trans H₂.symm)
    · rfl
  subst touch
  have hQall : c.W.powersetCard 3 = ((univ : B0SmallSet).powersetCard 3).map F := by rw [← hi,powersetCard_map]
  have hz : Z ∈ c.W.powersetCard 3 := mem_powersetCard.mpr ⟨P.WWW_subset_W c hZQ,h3 Z hZQ⟩
  rw [hQall] at hz
  obtain ⟨z,hz3,hzf⟩ := mem_map.mp hz
  rw [← WWWTriThird_surj] at hz3
  obtain ⟨k,_,rfl⟩ := mem_image.mp hz3
  let z := WWWTriThird k
  have hLp : L.map i ∈ ({T,V} : Finset Triple) := by
    rw [← hP]
    exact mem_map.mpr ⟨L,mem_insert_self _ _,rfl⟩
  have hMp : M.map i ∈ ({T,V} : Finset Triple) := by
    rw [← hP]
    exact mem_map.mpr ⟨M,mem_insert_of_mem (mem_singleton_self _),rfl⟩
  have hBound (e : B0SmallSet) (he : e.map i ∈ ({T,V} : Finset Triple)) : (e ∩ z).card ≤ 1 := by
    have heQ : e.map i ∈ Q := (insert_subset_iff.mpr ⟨hT,singleton_subset_iff.mpr hV⟩) he
    have hne : e.map i ≠ Z := by
      change e.map i ∈ insert T {V} at he
      simp only [mem_insert,mem_singleton] at he
      rcases he with h | h
      · exact fun E => hZT (E.symm.trans h)
      · exact fun E => hZV (E.symm.trans h)
    have h := P.card_inter_le_one_of_byACard c heQ hZQ hne
    change z.map i = Z at hzf
    rw [← hzf,← map_inter,card_map] at h
    exact h
  let p := WWWTriThirdPerm k
  let s := WWWTriThirdShape k
  have hp := wwwTriThirdAll k (hBound L hLp) (hBound M hMp)
  have huniv : (univ : B0SmallSet).map p.toEmbedding = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_map])
  refine ⟨p.toEmbedding.trans i,s,by rw [← map_map,huniv,hi],?_⟩
  let Fp := (Finset.mapEmbedding p.toEmbedding).toEmbedding
  have hcomp : Fp.trans F = (Finset.mapEmbedding (p.toEmbedding.trans i)).toEmbedding := by
    apply Function.Embedding.ext
    intro e
    exact map_map _ _ _
  rw [← hcomp,← map_map,hp,map_insert,hP,hzf,← hQe]

#print axioms Pack.label_three_WWW

end EFLF3.WeakCut
