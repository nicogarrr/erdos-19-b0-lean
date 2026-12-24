module

public import EFLF3.WeakCut.B0H8RedRows
public import EFLF3.WeakCut.B0H8RedCerts

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- Incrementally normalize a red graph with at most four edges. The table
checks one added pair at a time, and never enumerates complete packs. -/
theorem B0H8_normalize_red (R : B0SmallFamily)
    (hR : R ⊆ (univ : B0SmallSet).powersetCard 2) (hRc : R.card ≤ 4) :
    ∃ s : Fin 20, ∃ p : Equiv.Perm (Fin 8),
      (B0H8Red s).map (Finset.mapEmbedding p.toEmbedding).toEmbedding = R := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨B0H8Empty,Equiv.refl _,rfl⟩
  | @insert a V ha ih =>
    have haM : a ∈ (univ : B0SmallSet).powersetCard 2 := hR (mem_insert_self _ _)
    have hV : V ⊆ (univ : B0SmallSet).powersetCard 2 := (subset_insert _ _).trans hR
    rw [card_insert_of_notMem ha] at hRc
    obtain ⟨s,p,hP⟩ := ih hV (by omega)
    let i := p.toEmbedding
    let I := (Finset.mapEmbedding i).toEmbedding
    let b := a.map p.symm.toEmbedding
    have hbA : b.map i = a := by
      rw [map_map]
      ext x
      simp [i]
    have hbM : b ∈ B0H8Edges := by
      rw [← B0H8Edges_eq]
      exact mem_powersetCard.mpr ⟨subset_univ _,by rw [card_map]; exact (mem_powersetCard.mp haM).2⟩
    rw [← B0H8Edge_surj] at hbM
    obtain ⟨e,_,hEB⟩ := mem_image.mp hbM
    have hbN : B0H8Edge e ∉ B0H8Red s := by
      intro h
      apply ha
      change (B0H8Red s).map I = V at hP
      have J : I (B0H8Edge e) ∈ (B0H8Red s).map I := mem_map.mpr ⟨_,h,rfl⟩
      change (B0H8Edge e).map i ∈ _ at J
      rwa [hEB,hbA,hP] at J
    have hs : (B0H8Red s).card ≤ 3 := by
      have H := congrArg Finset.card hP
      rw [card_map] at H
      omega
    let key := B0H8Key s e
    let q := B0H8Perm key
    let J := (Finset.mapEmbedding q.toEmbedding).toEmbedding
    have hRow : (B0H8Red (B0H8Next key)).map J = insert (B0H8Edge e) (B0H8Red s) :=
      b0H8AllRows s e hs hbN
    refine ⟨B0H8Next key,q.trans p,?_⟩
    have hcomp : J.trans I = (Finset.mapEmbedding (q.trans p).toEmbedding).toEmbedding := by
      apply Function.Embedding.ext
      intro u
      exact map_map _ _ _
    rw [← hcomp,← map_map,hRow,map_insert]
    change insert ((B0H8Edge e).map i) ((B0H8Red s).map I) = _
    rw [hEB,hbA,hP]

/-- The 18 nonexceptional normalized red graphs carry a kernel-checked
weighted four-set certificate at the exact blue budget. -/
theorem B0H8_weighted_nonexceptional (s : Fin 20) (h₀ : s ≠ B0H8Empty) (hTri : s ≠ B0H8Triangle) :
    B0WeightedCert (univ : B0SmallSet) ∅ (B0H8Red s) (B0H8Cuts s) (8-(B0H8Red s).card) (B0H8Cap s) := by
  obtain ⟨hU,hCap,hGap⟩ := b0H8AllCerts s h₀ hTri
  refine ⟨fun U hu => ⟨subset_univ _,(hU U hu).1⟩,fun U hu => (hU U hu).2.1,
    fun U hu => (hU U hu).2.2,?_,hGap⟩
  intro e he hr _
  exact hCap e (B0H8Edges_eq ▸ he) hr

#print axioms B0H8_normalize_red
#print axioms B0H8_weighted_nonexceptional

end EFLF3.WeakCut
