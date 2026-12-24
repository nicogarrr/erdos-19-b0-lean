module
public import EFLF3.WeakCut.B0WWWTriData
@[expose] public section
namespace EFLF3.WeakCut
open Finset

def WWWTriCertCheck (i : Fin 107) : Prop :=
  let d := WWWTriTemplate i
  let T := WWWTriStd d.shape
  (∀ U ∈ d.cuts, U.card = 4 ∧ 0 < B0ForcedCost T d.red U ∧ B0ForcedCost T d.red U ≤ 2) ∧
  (∀ e ∈ WWWTriEdges d.shape, e ∉ d.red → (d.cuts.filter (e ⊆ ·)).card ≤ d.cap) ∧
  (4-d.red.card) * d.cap < ∑ U ∈ d.cuts, (3 - B0ForcedCost T d.red U)

instance (i : Fin 107) : Decidable (WWWTriCertCheck i) := by unfold WWWTriCertCheck; infer_instance

theorem WWWTriCertCheck.toWeighted {i : Fin 107} (h : WWWTriCertCheck i) :
    B0WeightedCert univ (WWWTriStd (WWWTriTemplate i).shape) (WWWTriTemplate i).red (WWWTriTemplate i).cuts
      (4 - (WWWTriTemplate i).red.card) (WWWTriTemplate i).cap := by
  rcases h with ⟨hU,hC,hG⟩
  refine ⟨fun U hu => ⟨subset_univ _,(hU U hu).1⟩,fun U hu => (hU U hu).2.1,
    fun U hu => (hU U hu).2.2,?_,hG⟩
  intro e he hr hT
  have hA : e ∈ WWWTriEdges (WWWTriTemplate i).shape := by
    rw [WWWTriEdges_eq]
    exact mem_filter.mpr ⟨he,hT⟩
  exact hC e hA hr

end EFLF3.WeakCut
