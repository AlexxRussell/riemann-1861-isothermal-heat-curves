module

public import Heat.Helmholtz.SheetMode

@[expose] public section

/-! Each mode is an eigenfunction and the horizontal conformal
factor is the squared modulus of the holomorphic derivative. -/

noncomputable section
namespace Heat.Helmholtz.Hol
open Complex Set Filter
open scoped ComplexConjugate
open scoped Topology ContDiff


open Flows Matrix

variable {x : Point} {h : ℂ → ℂ} {B : Set Point}

lemma mode_grad (L : ℂ →L[ℝ] ℝ) (α : ℝ) (ha : AnalyticAt ℂ h (proj x)) :
    gradient (mode L α h) x = ![mode L α (deriv h) x,mode L α (fun z => deriv h z * I) x,
      α * mode L α h x] := by
  funext i
  fin_cases i <;> simp [gradient,coord_zero L α ha,coord_one L α ha,coord_two]

lemma mode_lap (L : ℂ →L[ℝ] ℝ) (α : ℝ) (ha : AnalyticAt ℂ h (proj x)) :
    laplacian (mode L α h) x = α ^ 2 * mode L α h x := by
  have e₀ : coordinate 0 (mode L α h) =ᶠ[𝓝 x] mode L α (deriv h) :=
    (near_analytic ha).mono fun _ hh => coord_zero L α hh
  have e₁ : coordinate 1 (mode L α h) =ᶠ[𝓝 x] mode L α (fun z => deriv h z * I) :=
    (near_analytic ha).mono fun _ hh => coord_one L α hh
  have e₂ : coordinate 2 (mode L α h) = fun y => α * mode L α h y :=
    funext (coord_two L α h)
  have g₀ := congrFun (grad_congr e₀) 0
  have g₁ := congrFun (grad_congr e₁) 1
  have g₂ := ((partial_at' (mode_analytic L α ha).differentiableAt 2).const_mul α).deriv
  simp only [gradient] at g₀ g₁
  have hd := (ha.deriv.differentiableAt.hasDerivAt.mul_const I).deriv
  have hb : AnalyticAt ℂ (fun z => deriv h z * I) (proj x) := ha.deriv.mul analyticAt_const
  simp only [laplacian,Pi.add_apply,g₀,g₁,e₂,coord_zero L α ha.deriv,coord_one L α hb]
  unfold coordinate at g₂
  rw [show coordinate 2 (fun y => α * mode L α h y) x = α * coordinate 2 (mode L α h) x
    from g₂,coord_two]
  simp only [mode,hd,mul_assoc _ I I,I_mul_I,mul_neg_one,map_neg]
  ring

theorem mode_eigen (L : ℂ →L[ℝ] ℝ) (α : ℝ) (ha : ∀ x ∈ B, AnalyticAt ℂ h (proj x)) :
    EigenOn B (mode L α h) (α^2) :=
  ⟨fun x hx => (mode_analytic L α (ha x hx)).contDiffAt.contDiffWithinAt,
    fun x hx => mode_lap L α (ha x hx)⟩

lemma mode_regular (α β : ℝ) (ha : AnalyticAt ℂ h (proj x)) (hn : deriv h (proj x) ≠ 0) :
    regular (firstMode α h) (secondMode β h) x := by
  intro he
  have hh := congrFun he 2
  have he' : Real.exp (α*x 2) * Real.exp (β*x 2) * normSq (deriv h (proj x)) = 0 := by
    rw [mode_grad _ _ ha,mode_grad _ _ ha] at hh
    simp [crossProduct,mode] at hh
    rw [normSq_apply]
    linear_combination hh
  exact (mul_ne_zero (mul_ne_zero (Real.exp_ne_zero _) (Real.exp_ne_zero _))
    (by simpa using hn)) he'

lemma mode_gram (α β : ℝ) (ha : AnalyticAt ℂ h (proj x)) :
    gram (firstMode α h) (secondMode β h) x =
    ![(α * firstMode α h x)^2 + Real.exp (α*x 2)^2 * normSq (deriv h (proj x)),
      (α * firstMode α h x)*(β * secondMode β h x),
      (β * secondMode β h x)^2 + Real.exp (β*x 2)^2 * normSq (deriv h (proj x))] := by
  unfold firstMode secondMode gram
  rw [mode_grad _ _ ha,mode_grad _ _ ha]
  funext i
  fin_cases i <;> simp [mode,normSq_apply] <;> ring

lemma product_gradient {a b : Scalar} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    gradient (fun y => a y * b y) x = b x • gradient a x + a x • gradient b x := by
  funext i
  have he := ((partial_at' ha i).fun_mul (partial_at' hb i)).deriv
  simp only [Function.update_eq_self] at he
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,gradient,mul_comm (b x)]
  exact he

end Heat.Helmholtz.Hol
