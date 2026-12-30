module

public import Heat.Flows.TransportRealize

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Frobenius
open Metric
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {J K : Segment} {p q : Labels} {x y : ℝ} {C D : Labels → E →L[ℝ] E}



variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} {R : ι → Labels → E →L[ℝ] F} {S T : ι → ι}


def admissible (R : ι → Labels → E →L[ℝ] F) (p : Labels) : Submodule ℝ E where
  carrier := {z | Satisfies R p z}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun {_ _} h k i => by rw [map_add,h i,k i,zero_add]
  smul_mem' := fun c _ h i => by rw [map_smul,h i,smul_zero]

variable {f g : Labels → E}

lemma Parallel.add (hf : Parallel C D p f) (hg : Parallel C D p g) :
    Parallel C D p (fun t => f t + g t) := by
  refine ⟨fun k => (hf.1 k).add (hg.1 k),?_⟩
  have hh := ((hf.1 1).differentiableAt (by simp)).hasFDerivAt.add
    ((hg.1 1).differentiableAt (by simp)).hasFDerivAt
  erw [hh.fderiv]
  exact ⟨(congrArg₂ (·+·) hf.2.1 hg.2.1).trans (map_add _ _ _).symm,
    (congrArg₂ (·+·) hf.2.2 hg.2.2).trans (map_add _ _ _).symm⟩

lemma Parallel.smul (hf : Parallel C D p f) (c : ℝ) :
    Parallel C D p (fun t => c • f t) := by
  refine ⟨fun k => contDiffAt_const.smul (hf.1 k),?_⟩
  have hh := ((hf.1 1).differentiableAt (by simp)).hasFDerivAt.const_smul c
  erw [hh.fderiv]
  exact ⟨(congrArg (c • ·) hf.2.1).trans (map_smul _ _ _).symm,
    (congrArg (c • ·) hf.2.2).trans (map_smul _ _ _).symm⟩

end Frobenius
end Heat.Flows
