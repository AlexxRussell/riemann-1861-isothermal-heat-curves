module

public import Heat.Flows.SplitOffset
public import Heat.Flows.SplitSphere

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

namespace Root

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}

variable {a b : ℝ → ℝ} {c d k s : ℝ}

variable {p q ℓ m : ℝ} {α β : ℝ → ℝ}


/-- The two characteristic coordinates have zero mixed derivative.
Only the coefficient of the second pure derivative has a coupling.
The off-diagonal entry of the base matrix is immaterial. -/
def base (k ℓ m : ℝ) (a : Labels → ℝ) (z : Labels) : Point :=
  ![4*z 0,a z,k*z 0+ℓ*z 1+m]

def rate (ℓ m : ℝ) (y : ℝ) := ℓ*y+m

variable {l : Labels → ℝ}

lemma action (l : Labels → ℝ) (d k ℓ m : ℝ)
    (hw : AnalyticAt ℝ (W t) (z 0)) (hv : AnalyticAt ℝ (V t) (z 1)) :
    normal (mixed W V t) z ⬝ᵥ base k ℓ m l z + fderiv ℝ (mixed W V t) z ![4,d] =
      L radius 4 (W t) (z 0) + L (rate ℓ m) d (V t) (z 1) +
        k*z 0*deriv (deriv (V t)) (z 1) := by
  obtain ⟨hz,hh⟩ := mixed_action radius (rate ℓ m) 4 d hw hv
  let H := normal (mixed W V t) z
  have hy : H 2 = deriv (deriv (V t)) (z 1) := by
    have ha : AnalyticAt ℝ (mixed W V t) z := (analytic_scalar 0 hw).add (analytic_scalar 1 hv)
    have he : step e₂ (mixed W V t) =ᶠ[𝓝 z] fun y => deriv (V t) (y 1) := by
      filter_upwards [(continuous_apply 0).continuousAt.eventually hw.eventually_analyticAt,
        (continuous_apply 1).continuousAt.eventually hv.eventually_analyticAt] with y hy hz'
      exact (mixed_first hy hz').2
    unfold H
    rw [normal_steps ha]
    change step e₂ (step e₂ (mixed W V t)) z = _
    rw [step_eq _ he,step_pure _ _ hv.deriv]
    simp [e₂]
  have e : base k ℓ m l z = diagonals radius (rate ℓ m) z +
      l z • cross + (k*z 0) • last := by
    apply three_coords <;>
      simp only [base,diagonals,rate,radius,cross,last,Matrix.cons_val,Pi.add_apply,
        Pi.smul_apply,smul_eq_mul] <;> ring
  have ht : normal (mixed W V t) z ⬝ᵥ last = deriv (deriv (V t)) (z 1) := by
    change H ⬝ᵥ last = _
    simp only [dot₃,last,Matrix.cons_val,mul_zero,zero_add,mul_one,hy]
  rw [e,dotProduct_add,dotProduct_add,dotProduct_smul,dotProduct_smul,hz,ht,
    smul_eq_mul,smul_eq_mul]
  linear_combination hh

theorem equations (hw : Good (proj 0 U) I W) (hv : Good (proj 1 U) I V) :
    Equations U I 4 d cross (base k ℓ m l) (mixed W V) ↔
      ∀ t ∈ I, ∀ z ∈ U, errorTerm radius 4 W t (z 0) + errorTerm (rate ℓ m) d V t (z 1) =
        k*z 0*deriv (deriv (V t)) (z 1) := by
  have e (t) (ht : t ∈ I) (z) (hz : z ∈ U) :=
    action l d k ℓ m (hw.spatial t ht _ (mem_proj 0 hz)) (hv.spatial t ht _ (mem_proj 1 hz))
  have h (t) (ht : t ∈ I) (z) (hz : z ∈ U) :
      HasDerivAt (fun s => mixed W V s z) (time W t (z 0) + time V t (z 1)) t :=
    (hw.has_time ht (mem_proj 0 hz)).add (hv.has_time ht (mem_proj 1 hz))
  constructor
  · intro he t ht z hz
    have hh := ((h t ht z hz).unique (he t ht z hz).2.2).trans (e t ht z hz)
    unfold errorTerm
    linarith
  intro he t ht z hz
  refine ⟨((hw.mixed hv).spatial _ ht _ hz).contDiffAt,
    (mixed_action radius (rate ℓ m) 4 d (hw.spatial t ht _ (mem_proj 0 hz))
      (hv.spatial t ht _ (mem_proj 1 hz))).1,(h t ht z hz).congr_deriv ?_⟩
  rw [e t ht z hz]
  have hh := he _ ht _ hz
  unfold errorTerm at hh
  linarith

end Root
end Split
end Heat.Flows
