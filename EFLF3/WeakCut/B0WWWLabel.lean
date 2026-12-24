module

public import EFLF3.WeakCut.B0WeightedCertificate

@[expose] public section
namespace EFLF3.WeakCut
open Finset

abbrev B0SmallSet := Finset (Fin 8)
abbrev B0SmallFamily := Finset B0SmallSet
abbrev B0StdWWW : B0SmallSet := {0,1,2}
abbrev B0CrossRoot : B0SmallSet := {0,3}
abbrev B0OutsideRoot : B0SmallSet := {3,4}

/-- An arbitrary list of distinct prescribed W labels extends to a labeling
of all eight vertices. Indices before the end of the list are pinned. -/
theorem B0_pin_labels {W : Finset Point} (hW : W.card = 8) (L : List Point)
    (hL : L.Nodup) (hWL : ∀ x ∈ L, x ∈ W) :
    ∃ i : Fin 8 ↪ Point, (univ : B0SmallSet).map i = W ∧
      ∀ (j : Fin 8) (h : j.val < L.length), i j = L[j.val] := by
  classical
  let S : B0SmallSet := univ.filter fun j => j.val < L.length
  let f : Fin 8 → Point := fun j => L[j.val]?.getD 0
  have hs (j : Fin 8) : j ∈ S ↔ j.val < L.length := by simp [S]
  have hf (j : Fin 8) (h : j.val < L.length) : f j = L[j.val] := by
    dsimp [f]
    rw [List.getElem?_eq_getElem h]
    rfl
  have him : S.image f ⊆ W := by
    intro x hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    have H := (hs j).mp hj
    rw [hf j H]
    exact hWL _ (List.getElem_mem H)
  have hinj : Set.InjOn f (↑S : Set (Fin 8)) := by
    intro i hi j hj hE
    have Hi := (hs i).mp hi
    have Hj := (hs j).mp hj
    rw [hf i Hi,hf j Hj] at hE
    exact Fin.ext (hL.getElem_inj.mp hE)
  obtain ⟨g,hg⟩ := exists_equiv_extend_of_card_eq (by simpa using hW.symm) him hinj
  let F : Fin 8 ↪ Point := g.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨F,?_,?_⟩
  · apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j,_,rfl⟩ := mem_map.mp hx
      exact (g j).2
    · rw [hW,card_map,card_univ,Fintype.card_fin]
  · intro j H
    exact (hg j ((hs j).mpr H)).trans (hf j H)

/-- A WWW line and one prescribed allowed marked pair may be labeled as
`{0,1,2}` and either `{0,3}` (touching) or `{3,4}` (exterior). -/
theorem B0_label_WWW_and_edge {W T e : Finset Point} (hW : W.card = 8)
    (hT : T ⊆ W) (hT3 : T.card = 3) (he : e ∈ W.powersetCard 2) (hAvoid : ¬ e ⊆ T) :
    ∃ i : Fin 8 ↪ Point, (univ : B0SmallSet).map i = W ∧ B0StdWWW.map i = T ∧
      (B0CrossRoot.map i = e ∨ B0OutsideRoot.map i = e) := by
  classical
  obtain ⟨heW,he2⟩ := mem_powersetCard.mp he
  by_cases hd : Disjoint e T
  · obtain ⟨a,b,c,hab,hac,hbc,hT'⟩ := card_eq_three.mp hT3
    obtain ⟨d,g,hdg,hE⟩ := card_eq_two.mp he2
    have ha : a ∈ T := hT'.symm ▸ mem_insert_self _ _
    have hb : b ∈ T := hT'.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hc : c ∈ T := hT'.symm ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    have hde : d ∈ e := hE.symm ▸ mem_insert_self _ _
    have hge : g ∈ e := hE.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have hdT : d ∉ T := disjoint_left.mp hd hde
    have hgT : g ∉ T := disjoint_left.mp hd hge
    have hdn (x : Point) (hx : x ∈ T) : x ≠ d := fun H => hdT (H ▸ hx)
    have hgn (x : Point) (hx : x ∈ T) : x ≠ g := fun H => hgT (H ▸ hx)
    have hn : [a,b,c,d,g].Nodup := by simp [hab,hac,hbc,hdg,hdn a ha,hdn b hb,hdn c hc,hgn a ha,hgn b hb,hgn c hc]
    have hl : ∀ x ∈ [a,b,c,d,g], x ∈ W := by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      · exact hT ha
      · exact hT hb
      · exact hT hc
      · exact heW hde
      · exact heW hge
    obtain ⟨i,hi,hI⟩ := B0_pin_labels hW [a,b,c,d,g] hn hl
    have h₀ : i 0 = a := hI 0 (by change 0 < 5; decide)
    have h₁ : i 1 = b := hI 1 (by change 1 < 5; decide)
    have h₂ : i 2 = c := hI 2 (by change 2 < 5; decide)
    have h₃ : i 3 = d := hI 3 (by change 3 < 5; decide)
    have h₄ : i 4 = g := hI 4 (by change 4 < 5; decide)
    refine ⟨i,hi,?_,Or.inr ?_⟩
    · rw [B0StdWWW,map_insert,map_insert,map_singleton,h₀,h₁,h₂,← hT']
    · rw [B0OutsideRoot,map_insert,map_singleton,h₃,h₄,← hE]
  · obtain ⟨a,ha⟩ : (e ∩ T).Nonempty := ne_empty_iff_nonempty.mp (fun J => hd (disjoint_iff_inter_eq_empty.mpr J))
    obtain ⟨d,hd'⟩ := sdiff_nonempty.mpr hAvoid
    have ⟨hae,haT⟩ := mem_inter.mp ha
    have ⟨hde,hdT⟩ := mem_sdiff.mp hd'
    have had : a ≠ d := fun H => hdT (H ▸ haT)
    have hE : ({a,d} : Finset Point) = e := eq_of_subset_of_card_le
      (insert_subset_iff.mpr ⟨hae,singleton_subset_iff.mpr hde⟩) (by rw [card_pair had,he2])
    have hTer : (T.erase a).card = 2 := by rw [card_erase_of_mem haT,hT3]
    obtain ⟨b,c,hbc,hBC⟩ := card_eq_two.mp hTer
    have hb' : b ∈ T.erase a := hBC.symm ▸ mem_insert_self _ _
    have hc' : c ∈ T.erase a := hBC.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have ⟨hba,hbT⟩ := mem_erase.mp hb'
    have ⟨hca,hcT⟩ := mem_erase.mp hc'
    have hT' : ({a,b,c} : Finset Point) = T := by rw [← hBC,insert_erase haT]
    have hbd : b ≠ d := fun H => hdT (H ▸ hbT)
    have hcd : c ≠ d := fun H => hdT (H ▸ hcT)
    have hn : [a,b,c,d].Nodup := by simp [hba.symm,hca.symm,hbc,had,hbd,hcd]
    have hl : ∀ x ∈ [a,b,c,d], x ∈ W := by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hT haT
      · exact hT hbT
      · exact hT hcT
      · exact heW hde
    obtain ⟨i,hi,hI⟩ := B0_pin_labels hW [a,b,c,d] hn hl
    have h₀ : i 0 = a := hI 0 (by change 0 < 4; decide)
    have h₁ : i 1 = b := hI 1 (by change 1 < 4; decide)
    have h₂ : i 2 = c := hI 2 (by change 2 < 4; decide)
    have h₃ : i 3 = d := hI 3 (by change 3 < 4; decide)
    refine ⟨i,hi,?_,Or.inl ?_⟩
    · rw [B0StdWWW,map_insert,map_insert,map_singleton,h₀,h₁,h₂,← hT']
    · rw [B0CrossRoot,map_insert,map_singleton,h₀,h₃,hE]

#print axioms B0_pin_labels
#print axioms B0_label_WWW_and_edge

end EFLF3.WeakCut
