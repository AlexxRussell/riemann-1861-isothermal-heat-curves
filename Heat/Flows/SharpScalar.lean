module

public import Heat.Flows.SharpInfinite

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


lemma scalar_first {w : ℝ → ℝ} (hf : DifferentiableAt ℝ f x)
    (hw : DifferentiableAt ℝ w (f x)) (i : Fin 3) :
    coordinate i (w ∘ f) x = deriv w (f x) * coordinate i f x := by
  have he := hw.hasDerivAt.comp_of_eq (x i) (partial_at' hf i) (by rw [Function.update_eq_self])
  exact he.deriv

lemma scalar_lap {w : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f x) (hw : ContDiffAt ℝ 2 w (f x)) :
    laplacian (w ∘ f) x = (gradient f x ⬝ᵥ gradient f x)*deriv (deriv w) (f x) +
      laplacian f x*deriv w (f x) := by
  have h₁ := hf.differentiableAt (by decide)
  have hd : DifferentiableAt ℝ (deriv w) (f x) :=
    ((hw.fderiv_right (m := 1) (by norm_num)).clm_apply
      (contDiffAt_const (c := (1:ℝ)))).differentiableAt (by norm_num)
  have aux (i : Fin 3) :
      coordinate i (coordinate i (w ∘ f)) x =
        deriv (deriv w) (f x)*coordinate i f x*coordinate i f x +
          deriv w (f x)*coordinate i (coordinate i f) x := by
    have he : coordinate i (w ∘ f) =ᶠ[𝓝 x] fun y => deriv w (f y) * coordinate i f y := by
      filter_upwards [hf.eventually (by decide),hf.continuousAt.eventually (hw.eventually (by decide))]
        with y hy hy'
      exact scalar_first (hy.differentiableAt (by decide)) (hy'.differentiableAt (by decide)) i
    rw [coord_congr he]
    exact (Thermal.partial_product (hd.comp x h₁) (partial_at_diff hf i) i).trans
      (by rw [scalar_first h₁ hd];rfl)
  simp only [laplacian,Pi.add_apply,aux,dot₃,gradient]
  ring

end Sharp
end Heat.Flows
