module
public import EFLF3.WeakCut.B0CutCertificate
public import Mathlib.Data.Fintype.Sum
@[expose] public section
namespace EFLF3.WeakCut
open Finset
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
private abbrev SmallSet := Finset (Fin 8)
private abbrev SmallGraph := Finset SmallSet
private def validThreeRed (R C : SmallGraph) (t m : ℕ) : Prop :=
  (∀ U ∈ C, U.card = 4) ∧ 0 < t ∧ t ≤ 2 ∧
  (∀ U ∈ C, (R.filter fun e => (e ∩ U).card = 1).card = t) ∧
  (∀ e ∈ (univ : SmallSet).powersetCard 2, e ∉ R → (C.filter (e ⊆ ·)).card ≤ m) ∧
  4 * m < C.card * (3-t)

private instance (R C : SmallGraph) (t m : ℕ) : Decidable (validThreeRed R C t m) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

private theorem allPairs8 : (univ : SmallSet).powersetCard 2 = {{0,1},{0,2},{0,3},{0,4},{0,5},{0,6},{0,7},{1,2},{1,3},{1,4},{1,5},{1,6},{1,7},{2,3},{2,4},{2,5},{2,6},{2,7},{3,4},{3,5},{3,6},{3,7},{4,5},{4,6},{4,7},{5,6},{5,7},{6,7}} := by decide


/-- Relabel the graph and its certificate by an arbitrary permutation. -/
private theorem validThreeRed_permute (p : Equiv.Perm (Fin 8)) {R C : SmallGraph} {t m : ℕ}
    (h : validThreeRed R C t m) :
    validThreeRed (R.map (Finset.mapEmbedding p.toEmbedding).toEmbedding)
      (C.map (Finset.mapEmbedding p.toEmbedding).toEmbedding) t m := by
  classical
  obtain ⟨hC,ht,ht',hRed,hCap,hSlack⟩ := h
  let F := (Finset.mapEmbedding p.toEmbedding).toEmbedding
  have fdef (u : SmallSet) : F u = u.map p.toEmbedding := rfl
  refine ⟨?_,ht,ht',?_,?_,?_⟩
  · intro U hU
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hU
    rw [fdef,card_map]
    exact hC u hu
  · intro U hU
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hU
    rw [filter_map,card_map,← hRed u hu]
    congr 1
    ext e
    simp only [mem_filter,Function.comp_def]
    change (e ∈ R ∧ ((e.map p.toEmbedding) ∩ (u.map p.toEmbedding)).card = 1) ↔ _
    simp only [← map_inter,card_map]
  · intro e he hne
    let a := e.map p.symm.toEmbedding
    have hae : F a = e := by
      rw [fdef,map_map]
      have hId : p.symm.toEmbedding.trans p.toEmbedding = Function.Embedding.refl (Fin 8) := by
        apply Function.Embedding.ext
        intro z
        exact p.apply_symm_apply z
      rw [hId,map_refl]
    have ha : a ∈ (univ : SmallSet).powersetCard 2 := mem_powersetCard.mpr
      ⟨subset_univ _,by dsimp [a]; rw [card_map]; exact (mem_powersetCard.mp he).2⟩
    have har : a ∉ R := fun H => hne (mem_map.mpr ⟨a,H,hae⟩)
    rw [← hae,filter_map,card_map]
    convert hCap a ha har using 2
    ext u
    simp only [mem_filter,Function.comp_def]
    change (u ∈ C ∧ (a.map p.toEmbedding) ⊆ (u.map p.toEmbedding)) ↔ _
    simp only [map_subset_map]
  · rwa [card_map]

private theorem validThreeRed_relabel (p : Equiv.Perm (Fin 8)) {R C R' : SmallGraph} {t m : ℕ}
    (h : validThreeRed R C t m)
    (hR : R.map (Finset.mapEmbedding p.toEmbedding).toEmbedding = R') :
    ∃ C' t' m', validThreeRed R' C' t' m' := by
  exact ⟨_,t,m,hR ▸ validThreeRed_permute p h⟩

private theorem certTriangle : validThreeRed {{0,1},{0,2},{1,2}} {{0,1,3,7},{0,1,4,6},{0,1,5,6},{0,2,3,4},{0,2,3,5},{0,2,6,7},{0,4,5,7},{1,3,4,5},{1,3,5,7},{1,4,6,7},{2,3,4,7},{2,4,5,6},{2,5,6,7}} 2 3 := by decide

private theorem certStar : validThreeRed {{0,1},{0,2},{0,3}} {{0,1,2,4},{0,1,3,5},{0,2,3,6}} 1 1 := by decide

private theorem certPath4 : validThreeRed {{0,1},{1,2},{2,3}} {{0,1,2,4},{0,1,5,6},{1,2,3,7}} 1 1 := by decide

private theorem certPathPlusEdge : validThreeRed {{0,1},{0,2},{3,4}} {{0,1,3,4},{0,1,5,6},{2,3,4,5}} 1 1 := by decide

private theorem certMatching : validThreeRed {{0,1},{2,3},{4,5}} {{0,1,2,6},{0,1,3,7},{2,4,5,7}} 1 1 := by decide

private theorem lookupThreeRed_common (g : SmallSet)
    (hg : g ∈ (univ : SmallSet).powersetCard 2) (ha : g ≠ {0,1}) (hb : g ≠ {0,2}) :
    ∃ C t m, validThreeRed {{0,1},{0,2},g} C t m := by
  rw [allPairs8] at hg
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (ha rfl)
  · exact False.elim (hb rfl)
  · exact validThreeRed_relabel (Equiv.refl (Fin 8)) certStar (by decide)
  · exact validThreeRed_relabel (Equiv.swap (3 : Fin 8) 4) certStar (by decide)
  · exact validThreeRed_relabel (Equiv.swap (3 : Fin 8) 5) certStar (by decide)
  · exact validThreeRed_relabel (Equiv.swap (3 : Fin 8) 6) certStar (by decide)
  · exact validThreeRed_relabel (Equiv.swap (3 : Fin 8) 7) certStar (by decide)
  · exact validThreeRed_relabel (Equiv.refl (Fin 8)) certTriangle (by decide)
  · exact validThreeRed_relabel ((Equiv.swap (0 : Fin 8) 2).trans (Equiv.swap (1 : Fin 8) 0)) certPath4 (by decide)
  · exact validThreeRed_relabel (((Equiv.swap (0 : Fin 8) 2).trans (Equiv.swap (1 : Fin 8) 0)).trans (Equiv.swap (3 : Fin 8) 4)) certPath4 (by decide)
  · exact validThreeRed_relabel (((Equiv.swap (0 : Fin 8) 2).trans (Equiv.swap (1 : Fin 8) 0)).trans (Equiv.swap (3 : Fin 8) 5)) certPath4 (by decide)
  · exact validThreeRed_relabel (((Equiv.swap (0 : Fin 8) 2).trans (Equiv.swap (1 : Fin 8) 0)).trans (Equiv.swap (3 : Fin 8) 6)) certPath4 (by decide)
  · exact validThreeRed_relabel (((Equiv.swap (0 : Fin 8) 2).trans (Equiv.swap (1 : Fin 8) 0)).trans (Equiv.swap (3 : Fin 8) 7)) certPath4 (by decide)
  · exact validThreeRed_relabel (Equiv.swap (0 : Fin 8) 1) certPath4 (by decide)
  · exact validThreeRed_relabel ((Equiv.swap (0 : Fin 8) 1).trans (Equiv.swap (3 : Fin 8) 4)) certPath4 (by decide)
  · exact validThreeRed_relabel ((Equiv.swap (0 : Fin 8) 1).trans (Equiv.swap (3 : Fin 8) 5)) certPath4 (by decide)
  · exact validThreeRed_relabel ((Equiv.swap (0 : Fin 8) 1).trans (Equiv.swap (3 : Fin 8) 6)) certPath4 (by decide)
  · exact validThreeRed_relabel ((Equiv.swap (0 : Fin 8) 1).trans (Equiv.swap (3 : Fin 8) 7)) certPath4 (by decide)
  · exact validThreeRed_relabel (Equiv.refl (Fin 8)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel (Equiv.swap (4 : Fin 8) 5) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel (Equiv.swap (4 : Fin 8) 6) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel (Equiv.swap (4 : Fin 8) 7) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel (Equiv.swap (3 : Fin 8) 5) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel (Equiv.swap (3 : Fin 8) 6) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel (Equiv.swap (3 : Fin 8) 7) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel ((Equiv.swap (3 : Fin 8) 5).trans (Equiv.swap (4 : Fin 8) 6)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel ((Equiv.swap (3 : Fin 8) 5).trans (Equiv.swap (4 : Fin 8) 7)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel ((Equiv.swap (3 : Fin 8) 6).trans (Equiv.swap (4 : Fin 8) 7)) certPathPlusEdge (by decide)

private theorem lookupThreeRed_separate (g : SmallSet)
    (hg : g ∈ (univ : SmallSet).powersetCard 2) (ha : g ≠ {0,1}) (hb : g ≠ {2,3}) :
    ∃ C t m, validThreeRed {{0,1},{2,3},g} C t m := by
  rw [allPairs8] at hg
  simp only [mem_insert,mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact False.elim (ha rfl)
  · exact validThreeRed_relabel (Equiv.swap (0 : Fin 8) 1) certPath4 (by decide)
  · exact validThreeRed_relabel ((Equiv.swap (0 : Fin 8) 1).trans (Equiv.swap (2 : Fin 8) 3)) certPath4 (by decide)
  · exact validThreeRed_relabel (Equiv.swap (2 : Fin 8) 4) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel ((Equiv.swap (2 : Fin 8) 5).trans (Equiv.swap (4 : Fin 8) 2)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel ((Equiv.swap (2 : Fin 8) 6).trans (Equiv.swap (4 : Fin 8) 2)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel ((Equiv.swap (2 : Fin 8) 7).trans (Equiv.swap (4 : Fin 8) 2)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel (Equiv.refl (Fin 8)) certPath4 (by decide)
  · exact validThreeRed_relabel (Equiv.swap (2 : Fin 8) 3) certPath4 (by decide)
  · exact validThreeRed_relabel ((Equiv.swap (0 : Fin 8) 1).trans (Equiv.swap (2 : Fin 8) 4)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel (((Equiv.swap (0 : Fin 8) 1).trans (Equiv.swap (2 : Fin 8) 5)).trans (Equiv.swap (4 : Fin 8) 2)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel (((Equiv.swap (0 : Fin 8) 1).trans (Equiv.swap (2 : Fin 8) 6)).trans (Equiv.swap (4 : Fin 8) 2)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel (((Equiv.swap (0 : Fin 8) 1).trans (Equiv.swap (2 : Fin 8) 7)).trans (Equiv.swap (4 : Fin 8) 2)) certPathPlusEdge (by decide)
  · exact False.elim (hb rfl)
  · exact validThreeRed_relabel (((Equiv.swap (0 : Fin 8) 2).trans (Equiv.swap (1 : Fin 8) 3)).trans (Equiv.swap (0 : Fin 8) 4)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel ((((Equiv.swap (0 : Fin 8) 2).trans (Equiv.swap (1 : Fin 8) 3)).trans (Equiv.swap (0 : Fin 8) 5)).trans (Equiv.swap (4 : Fin 8) 0)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel ((((Equiv.swap (0 : Fin 8) 2).trans (Equiv.swap (1 : Fin 8) 3)).trans (Equiv.swap (0 : Fin 8) 6)).trans (Equiv.swap (4 : Fin 8) 0)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel ((((Equiv.swap (0 : Fin 8) 2).trans (Equiv.swap (1 : Fin 8) 3)).trans (Equiv.swap (0 : Fin 8) 7)).trans (Equiv.swap (4 : Fin 8) 0)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel ((Equiv.swap (0 : Fin 8) 3).trans (Equiv.swap (1 : Fin 8) 4)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel (((Equiv.swap (0 : Fin 8) 3).trans (Equiv.swap (1 : Fin 8) 5)).trans (Equiv.swap (4 : Fin 8) 1)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel (((Equiv.swap (0 : Fin 8) 3).trans (Equiv.swap (1 : Fin 8) 6)).trans (Equiv.swap (4 : Fin 8) 1)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel (((Equiv.swap (0 : Fin 8) 3).trans (Equiv.swap (1 : Fin 8) 7)).trans (Equiv.swap (4 : Fin 8) 1)) certPathPlusEdge (by decide)
  · exact validThreeRed_relabel (Equiv.refl (Fin 8)) certMatching (by decide)
  · exact validThreeRed_relabel (Equiv.swap (5 : Fin 8) 6) certMatching (by decide)
  · exact validThreeRed_relabel (Equiv.swap (5 : Fin 8) 7) certMatching (by decide)
  · exact validThreeRed_relabel (Equiv.swap (4 : Fin 8) 6) certMatching (by decide)
  · exact validThreeRed_relabel (Equiv.swap (4 : Fin 8) 7) certMatching (by decide)
  · exact validThreeRed_relabel ((Equiv.swap (4 : Fin 8) 6).trans (Equiv.swap (5 : Fin 8) 7)) certMatching (by decide)

private theorem transportThreeRed {W : Finset Point} {R B : Finset (Finset Point)}
    (f : Fin 8 ↪ Point) (hW : (univ : SmallSet).map f = W)
    (hB : B ⊆ W.powersetCard 2) (hRB : Disjoint R B) (hBc : B.card = 4)
    {R₀ C₀ : SmallGraph} {t m : ℕ} (hR : R₀.map (Finset.mapEmbedding f).toEmbedding = R)
    (h : validThreeRed R₀ C₀ t m) :
    ∃ U ∈ W.powersetCard 4, signedCost R B U = 1 ∨ signedCost R B U = 2 := by
  classical
  obtain ⟨hC,ht,ht',hRed,hCap,hSlack⟩ := h
  let F := (Finset.mapEmbedding f).toEmbedding
  have fdef (u : SmallSet) : F u = u.map f := rfl
  have hP (n : ℕ) : W.powersetCard n = ((univ : SmallSet).powersetCard n).map F := by
    rw [← hW,powersetCard_map]
  refine signedCost_of_cut_certificate (C := C₀.map F) (t := t) (m := m) hB hRB ?_ ht ht' ?_ ?_ ?_
  · rw [hP]
    exact map_subset_map.mpr (fun U hU => mem_powersetCard.mpr ⟨subset_univ _,hC U hU⟩)
  · intro U hU
    obtain ⟨u,hu,rfl⟩ := mem_map.mp hU
    rw [← hR,filter_map,card_map,← hRed u hu]
    congr 1
    ext e
    simp only [mem_filter,Function.comp_def]
    change (e ∈ R₀ ∧ ((e.map f) ∩ (u.map f)).card = 1) ↔ _
    simp only [← map_inter,card_map]
  · intro e he her
    rw [hP] at he
    obtain ⟨a,ha,rfl⟩ := mem_map.mp he
    rw [filter_map,card_map]
    have hn : a ∉ R₀ := fun H => her (hR ▸ mem_map.mpr ⟨a,H,rfl⟩)
    convert hCap a ha hn using 2
    ext u
    simp only [mem_filter,Function.comp_def,fdef,map_subset_map]
  · rwa [hBc,card_map]

private theorem exists_emb_three {W : Finset Point} (hW : W.card = 8)
    {a b c : Point} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ F : Fin 8 ↪ Point, (univ : SmallSet).map F = W ∧ F 0 = a ∧ F 1 = b ∧ F 2 = c := by
  let f : Fin 8 → Point := fun i => if i = 0 then a else if i = 1 then b else c
  have hf : image f ({0,1,2} : SmallSet) ⊆ W := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rcases mem_insert.mp hi with rfl | H
    · simpa [f] using ha
    rcases mem_insert.mp H with rfl | H
    · simpa [f] using hb
    obtain rfl := mem_singleton.mp H
    simpa [f] using hc
  have hi : Set.InjOn f (↑({0,1,2} : SmallSet) : Set (Fin 8)) := by
    intro i hi j hj H
    change i ∈ ({0,1,2} : SmallSet) at hi
    change j ∈ ({0,1,2} : SmallSet) at hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
      simp_all [f,hab.symm,hac.symm,hbc.symm]
  obtain ⟨G,hG⟩ := exists_equiv_extend_of_card_eq (by simpa using hW.symm) hf hi
  let F : Fin 8 ↪ Point := G.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨F,?_,?_,?_,?_⟩
  · apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_map.mp hy
      exact (G i).2
    · rw [hW,card_map,card_univ,Fintype.card_fin]
  · simpa [F,f] using hG 0 (by simp)
  · simpa [F,f] using hG 1 (by simp)
  · simpa [F,f] using hG 2 (by simp)

private theorem exists_emb_four {W : Finset Point} (hW : W.card = 8)
    {a b c d : Point} (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hd : d ∈ W)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ F : Fin 8 ↪ Point, (univ : SmallSet).map F = W ∧ F 0 = a ∧ F 1 = b ∧ F 2 = c ∧ F 3 = d := by
  let f : Fin 8 → Point := fun i => if i = 0 then a else if i = 1 then b else if i = 2 then c else d
  have hf : image f ({0,1,2,3} : SmallSet) ⊆ W := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> simp [f,ha,hb,hc,hd]
  have hi : Set.InjOn f (↑({0,1,2,3} : SmallSet) : Set (Fin 8)) := by
    intro i hi j hj H
    change i ∈ ({0,1,2,3} : SmallSet) at hi
    change j ∈ ({0,1,2,3} : SmallSet) at hj
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      simp_all [f,hab.symm,hac.symm,had.symm,hbc.symm,hbd.symm,hcd.symm]
  obtain ⟨G,hG⟩ := exists_equiv_extend_of_card_eq (by simpa using hW.symm) hf hi
  let F : Fin 8 ↪ Point := G.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  refine ⟨F,?_,?_,?_,?_,?_⟩
  · apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨i,_,rfl⟩ := mem_map.mp hy
      exact (G i).2
    · rw [hW,card_map,card_univ,Fintype.card_fin]
  · simpa [F,f] using hG 0 (by simp)
  · simpa [F,f] using hG 1 (by simp)
  · simpa [F,f] using hG 2 (by simp)
  · simpa [F,f] using hG 3 (by simp)


private theorem closeLabeledThreeRed {W : Finset Point} {R B : Finset (Finset Point)}
    (hr : R ⊆ W.powersetCard 2) (hb : B ⊆ W.powersetCard 2) (hRB : Disjoint R B)
    (hRc : R.card = 3) (hBc : B.card = 4)
    {e f : Finset Point} (he : e ∈ R) (hf : f ∈ R) (hef : e ≠ f)
    (i : Fin 8 ↪ Point) (hi : (univ : SmallSet).map i = W) {e₀ f₀ : SmallSet}
    (hE : e₀.map i = e) (hF : f₀.map i = f)
    (hLookup : ∀ g ∈ (univ : SmallSet).powersetCard 2, g ≠ e₀ → g ≠ f₀ →
      ∃ C t m, validThreeRed {e₀,f₀,g} C t m) :
    ∃ U ∈ W.powersetCard 4, signedCost R B U = 1 ∨ signedCost R B U = 2 := by
  classical
  have hfe : f ∈ R.erase e := mem_erase.mpr ⟨hef.symm,hf⟩
  have hcard : ((R.erase e).erase f).card = 1 := by rw [card_erase_of_mem hfe,card_erase_of_mem he,hRc]
  obtain ⟨g,hg⟩ := card_eq_one.mp hcard
  have hg' : g ∈ (R.erase e).erase f := hg.symm ▸ mem_singleton_self g
  have hgf := (mem_erase.mp hg').1
  have hge := (mem_erase.mp (mem_erase.mp hg').2).1
  have hgr := (mem_erase.mp (mem_erase.mp hg').2).2
  have hR : ({e,f,g} : Finset (Finset Point)) = R := by
    rw [← hg,insert_erase hfe,insert_erase he]
  have hP : W.powersetCard 2 = ((univ : SmallSet).powersetCard 2).map (Finset.mapEmbedding i).toEmbedding := by
    rw [← hi,powersetCard_map]
  have hgm := hr hgr
  rw [hP] at hgm
  obtain ⟨g₀,hg₀,hIg⟩ := mem_map.mp hgm
  change g₀.map i = g at hIg
  obtain ⟨C,t,m,hC⟩ := hLookup g₀ hg₀ (fun H => hge (hIg.symm.trans (H ▸ hE)))
    (fun H => hgf (hIg.symm.trans (H ▸ hF)))
  apply transportThreeRed i hi hb hRB hBc (R₀ := {e₀,f₀,g₀}) (C₀ := C) ?_ hC
  simp only [map_insert,map_singleton]
  change ({e₀.map i,f₀.map i,g₀.map i} : Finset (Finset Point)) = R
  rwa [hE,hF,hIg]

/-- The three-red seven-edge signed graph case, with no vertex-degree premise. -/
theorem signedCost_sevenEdges_three_red {W : Finset Point} {R B : Finset (Finset Point)}
    (hW : W.card = 8) (hr : R ⊆ W.powersetCard 2) (hb : B ⊆ W.powersetCard 2)
    (hRB : Disjoint R B) (hRc : R.card = 3) (hBc : B.card = 4) :
    ∃ U ∈ W.powersetCard 4, signedCost R B U = 1 ∨ signedCost R B U = 2 := by
  classical
  obtain ⟨e,he⟩ := card_pos.mp (show 0 < R.card by omega)
  have hCard : (R.erase e).card = 2 := by rw [card_erase_of_mem he,hRc]
  obtain ⟨f,hf'⟩ := card_pos.mp (show 0 < (R.erase e).card by omega)
  obtain ⟨hfe,hf⟩ := mem_erase.mp hf'
  obtain ⟨heW,he₂⟩ := mem_powersetCard.mp (hr he)
  obtain ⟨hfW,hf₂⟩ := mem_powersetCard.mp (hr hf)
  by_cases hDis : Disjoint e f
  · obtain ⟨a,b,hab,hE⟩ := card_eq_two.mp he₂
    obtain ⟨c,d,hcd,hF⟩ := card_eq_two.mp hf₂
    have hae : a ∈ e := hE.symm ▸ mem_insert_self _ _
    have hbe : b ∈ e := hE.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have hcf : c ∈ f := hF.symm ▸ mem_insert_self _ _
    have hdf : d ∈ f := hF.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    have aux {x y} (hx : x ∈ e) (hy : y ∈ f) : x ≠ y := fun H => disjoint_left.mp hDis hx (H.symm ▸ hy)
    obtain ⟨i,hi,ha,hb',hc,hd⟩ := exists_emb_four hW (heW hae) (heW hbe) (hfW hcf) (hfW hdf)
      hab (aux hae hcf) (aux hae hdf) (aux hbe hcf) (aux hbe hdf) hcd
    refine closeLabeledThreeRed hr hb hRB hRc hBc he hf hfe.symm i hi (e₀ := {0,1}) (f₀ := {2,3}) ?_ ?_ lookupThreeRed_separate
    · rw [map_insert,map_singleton,ha,hb',hE]
    · rw [map_insert,map_singleton,hc,hd,hF]
  · have hI : (e ∩ f).Nonempty := ne_empty_iff_nonempty.mp (fun H => hDis (disjoint_iff_inter_eq_empty.mpr H))
    obtain ⟨a,ha⟩ := hI
    have ⟨hae,haf⟩ := mem_inter.mp ha
    have he₁ : (e.erase a).card = 1 := by rw [card_erase_of_mem hae,he₂]
    have hf₁ : (f.erase a).card = 1 := by rw [card_erase_of_mem haf,hf₂]
    obtain ⟨b,hbe⟩ := card_eq_one.mp he₁
    obtain ⟨c,hcf⟩ := card_eq_one.mp hf₁
    have hB : b ∈ e.erase a := hbe.symm ▸ mem_singleton_self b
    have hC : c ∈ f.erase a := hcf.symm ▸ mem_singleton_self c
    have hE : ({a,b} : Finset Point) = e := by rw [← hbe,insert_erase hae]
    have hF : ({a,c} : Finset Point) = f := by rw [← hcf,insert_erase haf]
    have hbc : b ≠ c := fun H => hfe (hF.symm.trans (H.symm ▸ hE))
    obtain ⟨i,hi,ha',hb',hc⟩ := exists_emb_three hW (heW hae) (heW (mem_of_mem_erase hB)) (hfW (mem_of_mem_erase hC))
      (mem_erase.mp hB).1.symm (mem_erase.mp hC).1.symm hbc
    refine closeLabeledThreeRed hr hb hRB hRc hBc he hf hfe.symm i hi (e₀ := {0,1}) (f₀ := {0,2}) ?_ ?_ lookupThreeRed_common
    · rwa [map_insert,map_singleton,ha',hb']
    · rwa [map_insert,map_singleton,ha',hc]

/-- Full (6,7,0) B0, combining the analytic star and strict sums with the
small kernel-checked certificate table for exactly three red marks. -/
theorem Pack.zeroToPositive_of_p_six_h_seven (P : Pack) (c : Cut)
    (hr : P.r c = 0) (hp : P.p c = 6) (hh : P.h c = 7) : P.B0Target := by
  have ht := P.tally c
  have hq : P.q c = 0 := by omega
  have hspec : 3 * P.h c < P.p c * (3+1) := by omega
  obtain ⟨S,hS,hSc⟩ := P.exists_retainAAA_le_marks c hspec
  by_cases hS₂ : (P.retainedMarks c S).card ≤ 2
  · exact P.zeroToPositive_of_p_six_h_seven_le_two_red c hr hp hh hS hS₂
  obtain ⟨hR,hB,hRB,hRc,hTot⟩ := P.markGraphs_spec c S
  obtain ⟨U,hU,hc⟩ := signedCost_sevenEdges_three_red c.card_W hR hB hRB (by omega) (by omega)
  obtain ⟨hUW,hU4⟩ := mem_powersetCard.mp hU
  refine ⟨c.retainAndEnter S U (P.pureAAASubset c hS) hUW
    (P.card_each ⟨S,(mem_filter.mp hS).1⟩) hU4,?_⟩
  rwa [P.r_of_signedGraph c S U hr hq hS hUW hU4]

#print axioms signedCost_sevenEdges_three_red
#print axioms Pack.zeroToPositive_of_p_six_h_seven

end EFLF3.WeakCut
