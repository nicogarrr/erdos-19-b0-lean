module

public import EFLF3.WeakCut.B0H8RedNormalize
public import EFLF3.WeakCut.B0H8BlueOnly
public import EFLF3.WeakCut.B0H8Triangle
public import EFLF3.WeakCut.B0WWWTriFourMarks

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- Exact exit on labeled W when the red graph has already been normalized. -/
theorem B0H8_normalized_exit {B : B0SmallFamily} (s : Fin 20)
    (hB : B ⊆ (univ : B0SmallSet).powersetCard 2) (hBc : (B0H8Red s).card + B.card = 8)
    (hRB : Disjoint (B0H8Red s) B) :
    ∃ U ∈ (univ : B0SmallSet).powersetCard 4,
      B0ForcedCost ∅ (B0H8Red s) U + (B.filter (· ⊆ U)).card = 1 ∨
      B0ForcedCost ∅ (B0H8Red s) U + (B.filter (· ⊆ U)).card = 2 := by
  by_cases h0 : s = B0H8Empty
  · subst s
    change 0 + B.card = 8 at hBc
    obtain ⟨U,hU,hCost⟩ := B0H8_blue_only B hB (by omega)
    exact ⟨U,hU,by simpa [B0ForcedCost,show B0H8Red B0H8Empty = ∅ from rfl] using hCost⟩
  by_cases hTri : s = B0H8Triangle
  · subst s
    have h3 : (B0H8Red B0H8Triangle).card = 3 := by decide
    exact B0H8_red_triangle B hB (by omega) hRB
  have hC := B0H8_weighted_nonexceptional s h0 hTri
  exact hC.witness hB (by omega) hRB (by simp)

private theorem B0H8_pull_back {W : Finset Point} {G : Finset (Finset Point)}
    (i : Fin 8 ↪ Point) (hW : (univ : B0SmallSet).map i = W) (hG : G ⊆ W.powersetCard 2) :
    ∃ G₀ : B0SmallFamily, G₀ ⊆ (univ : B0SmallSet).powersetCard 2 ∧
      G₀.map (Finset.mapEmbedding i).toEmbedding = G := by
  let I := (Finset.mapEmbedding i).toEmbedding
  let E := (univ : B0SmallSet).powersetCard 2
  let G₀ := E.filter (fun e => I e ∈ G)
  have hP : W.powersetCard 2 = E.map I := by
    rw [← hW,powersetCard_map]
  refine ⟨G₀,filter_subset _ _,?_⟩
  ext g
  simp only [G₀,mem_map,mem_filter]
  constructor
  · rintro ⟨e,⟨_,he⟩,rfl⟩
    exact he
  · intro hg
    have hr := hG hg
    rw [hP] at hr
    obtain ⟨e,he,rfl⟩ := mem_map.mp hr
    exact ⟨e,⟨he,hg⟩,rfl⟩

/-- A simple eight-edge signed graph on eight vertices, with at most four
red edges, admits a four-set of the weighted q=0 cost one or two. -/
theorem B0H8_signed_exit {W : Finset Point} {R B : Finset (Finset Point)}
    (hW : W.card = 8) (hR : R ⊆ W.powersetCard 2) (hB : B ⊆ W.powersetCard 2)
    (hRB : Disjoint R B) (hRc : R.card ≤ 4) (hTot : R.card + B.card = 8) :
    ∃ U ∈ W.powersetCard 4,
      B0ForcedCost ∅ R U + (B.filter (· ⊆ U)).card = 1 ∨
      B0ForcedCost ∅ R U + (B.filter (· ⊆ U)).card = 2 := by
  classical
  obtain ⟨i,hi,_⟩ := B0_pin_labels hW [] (by simp) (by simp)
  obtain ⟨R₀,hR₀,hRi⟩ := B0H8_pull_back i hi hR
  have hCr : R₀.card = R.card := by rw [← hRi,card_map]
  obtain ⟨s,p,hS⟩ := B0H8_normalize_red R₀ hR₀ (by omega)
  let j := p.toEmbedding.trans i
  let J := (Finset.mapEmbedding j).toEmbedding
  have hComp : ((Finset.mapEmbedding p.toEmbedding).toEmbedding.trans (Finset.mapEmbedding i).toEmbedding) = J := by
    apply Function.Embedding.ext
    intro x
    exact Finset.map_map _ _ _
  have hpU : (univ : B0SmallSet).map p.toEmbedding = univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_map])
  have hjW : (univ : B0SmallSet).map j = W := by rw [← map_map,hpU,hi]
  have hjR : (B0H8Red s).map J = R := by rw [← hComp,← map_map,hS,hRi]
  obtain ⟨B₀,hB₀,hjB⟩ := B0H8_pull_back j hjW hB
  have hRedSize : (B0H8Red s).card = R.card := by rw [← hjR,card_map]
  have hBlueSize : B₀.card = B.card := by rw [← hjB,card_map]
  have hD : Disjoint (B0H8Red s) B₀ := by
    apply disjoint_left.mpr
    intro e he hf
    have heR : J e ∈ R := hjR ▸ mem_map.mpr ⟨e,he,rfl⟩
    have heB : J e ∈ B := hjB ▸ mem_map.mpr ⟨e,hf,rfl⟩
    exact disjoint_left.mp hRB heR heB
  obtain ⟨V,hV,hCost⟩ := B0H8_normalized_exit s hB₀ (by omega) hD
  obtain ⟨hVU,h4⟩ := mem_powersetCard.mp hV
  refine ⟨V.map j,mem_powersetCard.mpr ⟨hjW ▸ map_subset_map.mpr hVU,by rwa [card_map]⟩,?_⟩
  have hForce : B0ForcedCost ∅ R (V.map j) = B0ForcedCost ∅ (B0H8Red s) V := by
    rw [← hjR,← show (∅ : B0SmallFamily).map J = ∅ from map_empty _]
    exact B0ForcedCost_map j ∅ (B0H8Red s) V
  have hBlue : (B.filter (· ⊆ V.map j)).card = (B₀.filter (· ⊆ V)).card := by
    rw [← hjB,filter_map,card_map]
    congr 1
    ext e
    simp only [mem_filter,Function.comp_def]
    change (e ∈ B₀ ∧ e.map j ⊆ V.map j) ↔ (e ∈ B₀ ∧ e ⊆ V)
    rw [map_subset_map]
  rwa [hForce,hBlue]

/-- The exact cut-only pFiveH8 field. No assumptions on old W degrees or
on mark anchors are needed beyond the original `Pack`/`Cut` axioms. -/
theorem Pack.zeroToPositive_of_p_five_h_eight (P : Pack) (c : Cut) (hr : P.r c = 0)
    (hp : P.p c = 5) (hh : P.h c = 8) (hq : P.q c = 0) : P.B0Target := by
  obtain ⟨S,hS,hSc⟩ := P.exists_retainAAA_le_marks c (t := 4) (by omega)
  obtain ⟨hR,hB,hRB,hRc,hTot⟩ := P.markGraphs_spec c S
  obtain ⟨U,hU,hCost⟩ := B0H8_signed_exit c.card_W hR hB hRB (by omega) (hTot.trans hh)
  obtain ⟨hUW,hU4⟩ := mem_powersetCard.mp hU
  have hQ : P.byACard c 0 = ∅ := card_eq_zero.mp hq
  refine ⟨c.retainAndEnter S U (P.pureAAASubset c hS) hUW
    (P.card_each ⟨S,(mem_filter.mp hS).1⟩) hU4,?_⟩
  rwa [P.r_of_weighted_cost c S U hr hS hUW hU4,hQ]

/-- Conditional exact B0 assembly after also closing pFiveH8. -/
structure B0AfterPSixSevenAndEight : Prop where
  lowPHighH : ∀ (P : Pack) (c : Cut), P.r c = 0 → 5 ≤ P.h c →
    (P.p c ≤ 4 ∨ P.p c = 5 ∧ P.h c ≤ 7) → P.B0Target
  hFourPLeFive : ∀ (P : Pack) (c : Cut), P.r c = 0 → P.h c = 4 → P.p c ≤ 5 → P.B0Target

theorem B0AfterPSixSevenAndEight.to_zeroToPositive (R : B0AfterPSixSevenAndEight) :
    ∀ (P : Pack) (c : Cut), P.r c = 0 → P.B0Target :=
  B0AfterPSixSeven.to_zeroToPositive
    { lowPHighH := R.lowPHighH
      hFourPLeFive := R.hFourPLeFive
      pFiveH8 := fun P c hr hp hh hq => P.zeroToPositive_of_p_five_h_eight c hr hp hh hq }

#print axioms B0H8_signed_exit
#print axioms Pack.zeroToPositive_of_p_five_h_eight
#print axioms B0AfterPSixSevenAndEight.to_zeroToPositive

end EFLF3.WeakCut
