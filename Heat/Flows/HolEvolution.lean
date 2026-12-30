module

public import Heat.Flows.HolHarmonic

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


/-- The complex evolution operators are the ordinary second derivative
and the radial operator 4(w j'' + j'). Keeping both constants makes
the descent and uniqueness arguments uniform. -/
def L (c u : ℝ) (j : ℂ → ℂ) (w : ℂ) :=
  ((c : ℂ) + u*w)*deriv (deriv j) w + u*deriv j w

def field (c u : ℝ) (f : Labels → ℝ) (w : ℂ) :=
  ((c : ℂ) + u*w)*deriv (gradC f) w + u*gradC f w

def R (c u : ℝ) (f : Labels → ℝ) (z : Labels) :=
  (c + u*z 0)*step e₁ (step e₁ f) z + u*z 1*step e₁ (step e₂ f) z + u*step e₁ f z

def J (c u : ℝ) (f : Labels → ℝ) (z : Labels) :=
  u*z 1*step e₁ (step e₁ f) z - (c + u*z 0)*step e₁ (step e₂ f) z - u*step e₂ f z

lemma field_L (c u : ℝ) (hj : AnalyticAt ℂ j (coords z)) :
    field c u (realPart j) (coords z) = L c u j (coords z) := by
  rw [field,L,(grad_germ hj).deriv_eq,grad_hol hj.differentiableAt]

lemma field_parts (c u : ℝ) (ha : AnalyticAt ℝ f z) (hh : harmonicAt f z) :
    realPart (field c u f) z = R c u f z ∧ imagPart (field c u f) z = J c u f z := by
  unfold realPart imagPart field R J
  rw [(grad_deriv ha hh).deriv,grad_eval]
  constructor <;> simp
  ring

lemma field_cr (c u : ℝ) (ho : IsOpen U) (ha : AnalyticOnNhd ℝ f U)
    (hh : ∀ z ∈ U, harmonicAt f z) (hz : z ∈ U) :
    CR (R c u f) (J c u f) z := by
  have hg := grad_analytic ho ha hh hz
  have hd : AnalyticAt ℂ (field c u f) (coords z) :=
    ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).mul hg.deriv).add
      (analyticAt_const.mul hg)
  have he : EqOn (realPart (field c u f)) (R c u f) U :=
    fun _ h => (field_parts c u (ha _ h) (hh _ h)).1
  have hj : EqOn (imagPart (field c u f)) (J c u f) U :=
    fun _ h => (field_parts c u (ha _ h) (hh _ h)).2
  have h := cr hd.differentiableAt
  unfold CR step at *
  rwa [(he.eventuallyEq_of_mem (ho.mem_nhds hz)).fderiv_eq,
    (hj.eventuallyEq_of_mem (ho.mem_nhds hz)).fderiv_eq] at h

end Hol
end Heat.Flows
