module

public import Heat.Flows.Relations

@[expose] public section

/-! Product and one-variable composition rules at a single spatial point. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


variable {p : Point} {f g : Scalar}

theorem coord_mul (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin 3) :
    coordinate i (fun x => f x * g x) p =
      coordinate i f p * g p + f p * coordinate i g p := by
  simpa only [Function.update_eq_self,coordinate] using
    ((partial_at' hf i).fun_mul (partial_at' hg i)).deriv

theorem grad_mul (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    gradient (fun x => f x * g x) p =
      g p • gradient f p + f p • gradient g p := by
  funext i
  simp only [gradient,Pi.add_apply,Pi.smul_apply,smul_eq_mul,coord_mul hf hg]
  ring

theorem coord_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (i : Fin 3) :
    coordinate i (fun x => f x + g x) p = coordinate i f p + coordinate i g p :=
  ((partial_at' hf i).fun_add (partial_at' hg i)).deriv

theorem grad_add (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    gradient (fun x => f x + g x) p = gradient f p + gradient g p :=
  funext (coord_add hf hg)

theorem lap_add (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    laplacian (fun x => f x + g x) p = laplacian f p + laplacian g p := by
  simpa only [one_mul,add_zero] using lap_affine hf hg 1 1 0

lemma second_mul (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) (i : Fin 3) :
    coordinate i (coordinate i (fun x => f x * g x)) p =
      coordinate i (coordinate i f) p * g p +
      2 * coordinate i f p * coordinate i g p + f p * coordinate i (coordinate i g) p := by
  have he : coordinate i (fun x => f x * g x) =ᶠ[𝓝 p]
      fun x => coordinate i f x * g x + f x * coordinate i g x := by
    filter_upwards [hf.eventually (by decide),hg.eventually (by decide)] with x hx hy
    exact coord_mul (hx.differentiableAt (by decide)) (hy.differentiableAt (by decide)) i
  have h₁ := hf.differentiableAt (by decide)
  have h₂ := hg.differentiableAt (by decide)
  have hu := partial_at_diff hf i
  have hv := partial_at_diff hg i
  rw [coord_congr he,coord_add (hu.fun_mul h₂) (h₁.fun_mul hv),coord_mul hu h₂,coord_mul h₁ hv]
  ring

theorem lap_mul (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) :
    laplacian (fun x => f x * g x) p =
      laplacian f p * g p + 2 * (gradient f p ⬝ᵥ gradient g p) + f p * laplacian g p := by
  simp only [laplacian,Pi.add_apply,second_mul hf hg,dot₃,gradient]
  ring

theorem coord_square (hf : ContDiffAt ℝ 2 f p) (i : Fin 3) :
    coordinate i (fun x => f x ^ 2) p = 2 * f p * coordinate i f p := by
  have h := hf.differentiableAt (by decide)
  simp only [sq,coord_mul h h]
  ring

theorem lap_square (hf : ContDiffAt ℝ 2 f p) :
    laplacian (fun x => f x ^ 2) p =
      2 * f p * laplacian f p + 2 * (gradient f p ⬝ᵥ gradient f p) := by
  simp only [sq,lap_mul hf hf]
  ring

variable {F : ℝ → ℝ}

lemma coord_scalar (hf : DifferentiableAt ℝ f p) (hF : DifferentiableAt ℝ F (f p)) (i : Fin 3) :
    coordinate i (F ∘ f) p = deriv F (f p) * coordinate i f p := by
  have h' : DifferentiableAt ℝ F (f (Function.update p i (p i))) := by simpa
  simpa only [Function.update_eq_self,Function.comp_def,coordinate] using
    (h'.hasDerivAt.comp (p i) (partial_at' hf i)).deriv

theorem grad_scalar (hf : DifferentiableAt ℝ f p) (hF : DifferentiableAt ℝ F (f p)) :
    gradient (F ∘ f) p = deriv F (f p) • gradient f p :=
  funext (coord_scalar hf hF)

lemma second_scalar (hf : ContDiffAt ℝ 2 f p) (hF : ContDiffAt ℝ 2 F (f p)) (i : Fin 3) :
    coordinate i (coordinate i (F ∘ f)) p =
       deriv (deriv F) (f p) * (coordinate i f p)^2 +
       deriv F (f p) * coordinate i (coordinate i f) p := by
  have he : coordinate i (F ∘ f) =ᶠ[𝓝 p] fun x => (deriv F ∘ f) x * coordinate i f x := by
    filter_upwards [hf.eventually (by decide),hf.continuousAt.eventually
      (hF.eventually (by decide))] with x hx hy
    exact coord_scalar (hx.differentiableAt (by decide)) (hy.differentiableAt (by decide)) i
  have hd := hf.differentiableAt (by decide)
  have hu : DifferentiableAt ℝ (deriv F) (f p) :=
    ((hF.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply
      (contDiffAt_const (c := (1 : ℝ)))).differentiableAt (by decide)
  rw [coord_congr he,coord_mul (hu.comp p hd) (partial_at_diff hf i),coord_scalar hd hu]
  simp only [Function.comp_apply]
  ring

theorem lap_scalar (hf : ContDiffAt ℝ 2 f p) (hF : ContDiffAt ℝ 2 F (f p)) :
    laplacian (F ∘ f) p =
      deriv (deriv F) (f p) * (gradient f p ⬝ᵥ gradient f p) +
      deriv F (f p) * laplacian f p := by
  simp only [laplacian,Pi.add_apply,second_scalar hf hF,dot₃,gradient]
  ring

end Heat.Weighted
