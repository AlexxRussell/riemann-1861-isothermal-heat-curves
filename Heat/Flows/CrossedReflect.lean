module

public import Heat.Flows.CrossedClassification

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace Crossed
open Heat.Weighted
variable {c : Point} {ρ : ℝ} {θ : Scalar}

def reflect (x : Point) : Point := fun i => x i.rev

lemma reflect_analytic (x : Point) : AnalyticAt ℝ reflect x := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  change ContDiffAt ℝ ω (fun y : Point => y i.rev) x
  fun_prop

lemma reflect_apply (x : Point) : reflect x = ![x 2,x 1,x 0] := by
  apply three_coords <;> rfl

lemma reflect_twice (x : Point) : reflect (reflect x) = x := by
  funext i
  simp [reflect]

lemma reflect_mem {p : Point} (hp : p ∈ ball c ρ) : reflect p ∈ ball (reflect c) ρ := by
  refine ⟨hp.1,?_⟩
  have hh : (p 0 - c 0)^2 + (p 1 - c 1)^2 + (p 2 - c 2)^2 < ρ^2 := hp.2
  change (p 2 - c 2)^2 + (p 1 - c 1)^2 + (p 0 - c 0)^2 < ρ^2
  linarith

lemma reflect_update (x : Point) (i : Fin 3) (t : ℝ) :
    reflect (Function.update x i t) = Function.update (reflect x) i.rev t := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

lemma reflect_deriv (i : Fin 3) (f : Scalar) :
    coordinate i (f ∘ reflect) = coordinate i.rev f ∘ reflect := by
  funext p
  simp only [coordinate,Function.comp_apply,reflect_update]
  rw [show reflect p i.rev = p i by simp [reflect]]

lemma reflect_grad (f : Scalar) (x : Point) :
    gradient (f ∘ reflect) x = reflect (gradient f (reflect x)) := by
  funext i
  exact congrFun (reflect_deriv i f) x

lemma reflect_lap (f : Scalar) (x : Point) :
    laplacian (f ∘ reflect) x = laplacian f (reflect x) := by
  simp only [laplacian,Pi.add_apply,reflect_deriv,Function.comp_apply]
  change coordinate 2 (coordinate 2 f) (reflect x) +
      coordinate 1 (coordinate 1 f) (reflect x) + coordinate 0 (coordinate 0 f) (reflect x) = _
  ring

lemma reflect_dot (x y : Point) : reflect x ⬝ᵥ reflect y = x ⬝ᵥ y := by
  simp only [reflect_apply,dot₃,cons_val]
  ring

end Crossed
end Transnormal
end Heat.Flows
