module

public import EFLF3.WeakCut.B0WWWSixData

@[expose] public section
namespace EFLF3.WeakCut
open Finset

/-- Computable test for a template, formulated over the exact 25 allowed
pairs to avoid re-enumerating unavailable pairs in each check. -/
def WWWSixCertCheck (i : Fin 30) : Prop :=
  let R := (WWWSixTemplate i).red
  let C := (WWWSixTemplate i).cuts
  (∀ U ∈ C, U.card = 4 ∧ 0 < B0ForcedCost {B0StdWWW} R U ∧ B0ForcedCost {B0StdWWW} R U ≤ 2) ∧
  (∀ e ∈ WWWAllowedEdges, e ∉ R → (C.filter (e ⊆ ·)).card ≤ 1) ∧
  (6 - R.card) < ∑ U ∈ C, (3 - B0ForcedCost {B0StdWWW} R U)

instance (i : Fin 30) : Decidable (WWWSixCertCheck i) := by
  unfold WWWSixCertCheck
  infer_instance

theorem WWWSixCertCheck.toWeighted {i : Fin 30} (h : WWWSixCertCheck i) :
    B0WeightedCert univ {B0StdWWW} (WWWSixTemplate i).red (WWWSixTemplate i).cuts
      (6 - (WWWSixTemplate i).red.card) 1 := by
  rcases h with ⟨hU,hC,hG⟩
  refine ⟨fun U h => ⟨subset_univ _,(hU U h).1⟩,fun U h => (hU U h).2.1,
    fun U h => (hU U h).2.2,?_,?_⟩
  · intro e he hr hT
    have hA : e ∈ WWWAllowedEdges := by
      rw [WWWAllowedEdges_eq]
      exact mem_filter.mpr ⟨he,hT _ (mem_singleton_self _)⟩
    exact hC e hA hr
  · rw [Nat.mul_one]
    exact hG

end EFLF3.WeakCut
