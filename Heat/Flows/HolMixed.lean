module

public import Heat.Flows.HolForm

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Hol
open Quadratic Split Bivariate
open scoped ContDiff

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {r s : ℝ} {d : Point} {A : Labels → Point}
    {t : ℝ} {x y : Point} {D : Form} {z : Labels} {U : Set Labels} {F : Profile}

variable {f g : Labels → ℝ} {w : ℂ} {j : ℂ → ℂ} {G : ℝ → ℂ → ℂ}

variable {c u : ℝ} {p : Space} {h : Space → ℝ}


lemma eval_deriv (hd : DifferentiableAt ℝ D p) (v w : Space) :
    fderiv ℝ D p v w = fderiv ℝ (fun l => D l w) p v := by
  rw [fderiv_clm_apply hd (differentiableAt_const w)]
  simp

lemma spatial_deriv (hf : DifferentiableAt ℝ (Function.uncurry F) (t,z)) (v : Labels) :
    fderiv ℝ (Function.uncurry F) (t,z) (0,v) = step v (F t) z :=
  (DFunLike.congr_fun (hf.hasFDerivAt.comp z (hasFDerivAt_prodMk_right t z)).fderiv v).symm

lemma time_deriv (hf : DifferentiableAt ℝ (Function.uncurry F) (t,z)) :
    HasDerivAt (fun s => F s z) (fderiv ℝ (Function.uncurry F) (t,z) τ) t := by
  have hp := (hasDerivAt_id' t).prodMk (hasDerivAt_const t z)
  have he := hf.hasFDerivAt.comp_hasDerivAt t hp
  exact he

lemma mixed_deriv (ho : IsOpen U) (hi : IsOpen I) (hf : Good U I F)
    (he : RealHeat U I c u F) (ht : t ∈ I) (hz : z ∈ U) (v : Labels) :
    fderiv ℝ (Function.uncurry fun t => step v (F t)) (t,z) τ =
    step v (R c u (F t)) z := by
  let H := fderiv ℝ (Function.uncurry F)
  have hv : Function.uncurry (fun t => step v (F t)) =ᶠ[𝓝 (t,z)] fun p => H p (0,v) := by
    filter_upwards [(hi.prod ho).mem_nhds (show (t,z) ∈ I ×ˢ U from ⟨ht,hz⟩)] with p hp
    exact (spatial_deriv ((hf.joint _ hp.1 _ hp.2).differentiableAt (by simp)) v).symm
  have ht' : Function.uncurry (fun t => R c u (F t)) =ᶠ[𝓝 (t,z)] fun p => H p τ := by
    filter_upwards [(hi.prod ho).mem_nhds (show (t,z) ∈ I ×ˢ U from ⟨ht,hz⟩)] with p hp
    exact (he _ hp.1 _ hp.2).2.unique
      (time_deriv ((hf.joint _ hp.1 _ hp.2).differentiableAt (by simp)))
  have hh : DifferentiableAt ℝ H (t,z) :=
    ((hf.joint _ ht _ hz).fderiv_right (m := 1) (by simp)).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ (Function.uncurry fun t => R c u (F t)) (t,z) :=
    ((hh.clm_apply (differentiableAt_const τ)).hasFDerivAt.congr_of_eventuallyEq ht').differentiableAt
  rw [← spatial_deriv ha,hv.fderiv_eq,ht'.fderiv_eq,← eval_deriv hh,← eval_deriv hh]
  exact ((hf.joint _ ht _ hz).isSymmSndFDerivAt (by simp)).eq _ _

end Hol
end Heat.Flows
