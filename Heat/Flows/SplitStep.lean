module

public import Heat.Flows.SplitFactor

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}


lemma pick_analytic (i : Fin 2) (z : Labels) : AnalyticAt ℝ (pick i) z := by
  apply ContDiffAt.analyticAt
  unfold pick
  fun_prop

lemma Good.pick (i : Fin 2) : Good U I (fun _ z => z i) :=
  Good.static (fun _ _ => pick_analytic i _)

lemma Good.project (i : Fin 2) (h : Good (proj i U) I W) :
    Good U I (fun t z => W t (z i)) :=
  h.comp (g := Split.pick i) (fun _ _ => pick_analytic i _) (mapsTo_image _ _)

lemma mem_proj (i : Fin 2) (hz : z ∈ U) : z i ∈ proj i U := mem_image_of_mem (pick i) hz

lemma step_eq (v : Labels) (he : f =ᶠ[𝓝 z] g) : step v f z = step v g z := by
  rw [step,step,he.fderiv_eq]

lemma step_pure {w : ℝ → ℝ} (v : Labels) (i : Fin 2) (hw : AnalyticAt ℝ w (z i)) :
    step v (fun y : Labels => w (y i)) z = deriv w (z i) * v i := by
  have hh := hw.differentiableAt.hasDerivAt.comp_hasFDerivAt z
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i |>.hasFDerivAt)
  exact DFunLike.congr_fun hh.fderiv v

lemma step_pick (v : Labels) (i : Fin 2) :
    step v (fun y : Labels => y i) z = v i :=
  DFunLike.congr_fun (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) i
    |>.hasFDerivAt (x := z) |>.fderiv) v

lemma step_sub (v : Labels) (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z) :
    step v (fun y => f y - g y) z = step v f z - step v g z :=
  DFunLike.congr_fun (hf.differentiableAt.hasFDerivAt.sub hg.differentiableAt.hasFDerivAt).fderiv v

lemma step_add (v : Labels) (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z) :
    step v (fun y => f y + g y) z = step v f z + step v g z :=
  DFunLike.congr_fun (hf.differentiableAt.hasFDerivAt.add hg.differentiableAt.hasFDerivAt).fderiv v

lemma step_mul (v : Labels) (hf : AnalyticAt ℝ f z) (hg : AnalyticAt ℝ g z) :
    step v (fun y => f y * g y) z = f z * step v g z + g z * step v f z := by
  have ht := DFunLike.congr_fun
    (hf.differentiableAt.hasFDerivAt.mul hg.differentiableAt.hasFDerivAt).fderiv v
  exact ht

lemma analytic_scalar {w : ℝ → ℝ} (i : Fin 2) (hw : AnalyticAt ℝ w (z i)) :
    AnalyticAt ℝ (fun y : Labels => w (y i)) z := hw.comp (f := pick i) (pick_analytic i z)

end Split
end Heat.Flows
