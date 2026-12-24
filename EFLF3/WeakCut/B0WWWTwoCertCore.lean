module

public import EFLF3.WeakCut.B0WWWTwoData

@[expose] public section
namespace EFLF3.WeakCut
open Finset

def WWWTwoCertCheck (i : Fin 39) : Prop :=
  let d := WWWTwoTemplate i
  let T := B0StdTwoWWW d.touch
  (∀ U ∈ d.cuts, U.card = 4 ∧ 0 < B0ForcedCost T d.red U ∧ B0ForcedCost T d.red U ≤ 2) ∧
  (∀ e ∈ WWWTwoAllowedEdges d.touch, e ∉ d.red → (d.cuts.filter (e ⊆ ·)).card ≤ 1) ∧
  (5 - d.red.card) < ∑ U ∈ d.cuts, (3 - B0ForcedCost T d.red U)

instance (i : Fin 39) : Decidable (WWWTwoCertCheck i) := by
  unfold WWWTwoCertCheck
  infer_instance

theorem WWWTwoCertCheck.toWeighted {i : Fin 39} (h : WWWTwoCertCheck i) :
    B0WeightedCert univ (B0StdTwoWWW (WWWTwoTemplate i).touch) (WWWTwoTemplate i).red (WWWTwoTemplate i).cuts
      (5 - (WWWTwoTemplate i).red.card) 1 := by
  rcases h with ⟨hU,hC,hG⟩
  refine ⟨fun U hu => ⟨subset_univ _,(hU U hu).1⟩,fun U hu => (hU U hu).2.1,
    fun U hu => (hU U hu).2.2,?_,?_⟩
  · intro e he hr hT
    have hA : e ∈ WWWTwoAllowedEdges (WWWTwoTemplate i).touch := by
      rw [WWWTwoAllowedEdges_eq]
      exact mem_filter.mpr ⟨he,hT⟩
    exact hC e hA hr
  · rw [Nat.mul_one]
    exact hG

end EFLF3.WeakCut
