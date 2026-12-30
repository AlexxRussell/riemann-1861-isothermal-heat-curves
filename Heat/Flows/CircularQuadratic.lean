module

public import Heat.Flows.CircularTensor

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

namespace Circular
open Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

variable {θ : Scalar} {μ ν η ε : ℝ}
local notation "z₀" => Heat.Weighted.Z

variable {v : germs p}

def quadratic (η ε a b c d : ℝ) (q : Labels) :=
  (η/2 * q 0 * q 0 + ε/2 * q 1 * q 1) +
    (a + b*q 1 + q 0 * (c + d*q 1))

lemma quadratic_analytic (η ε a b c d : ℝ) (q : Labels) :
    AnalyticAt ℝ (quadratic η ε a b c d) q := by
  apply ContDiffAt.analyticAt
  unfold quadratic
  fun_prop

def particular (p : Labels) (η ε : ℝ) :=
  scalar p (η/2) * label p 0 * label p 0 + scalar p (ε/2) * label p 1 * label p 1

lemma halves (p : Labels) (r : ℝ) : scalar p (r/2) + scalar p (r/2) = scalar p r := by
  change scalar p (r/2+r/2) = scalar p r
  rw [add_halves]

lemma Equations.quadratic (h : Equations v 0 0 η ε) :
    ∃ a b c d : ℝ, v = Bivariate.atPoint (quadratic_analytic η ε a b c d p) := by
  have hx : X (X (v - particular p η ε)) = scalar p 0 * (v - particular p η ε) := by
    rw [show scalar p 0 = 0 from rfl,zero_mul]
    have he := h.first
    unfold X at he
    simp [particular,X,he,show scalar p 0 = 0 from rfl,halves]
  have hy : Y (Y (v - particular p η ε)) = scalar p 0 * (v - particular p η ε) := by
    rw [show scalar p 0 = 0 from rfl,zero_mul]
    have he := h.second
    unfold Y at he
    simp [particular,Y,he,show scalar p 0 = 0 from rfl,halves]
  obtain ⟨a,b,c,d,hh⟩ := tensor hx hy
  have e (i : Fin 2) : ev p 0 i = 1 := by
    apply (Bivariate.eq_iff (analytic_scalar (z := p) i (even_analytic _ _))
      (analyticAt_const (v := (1:ℝ)))).mpr
    filter_upwards with z
    simp [evenMode]
  have f (i : Fin 2) : od p 0 i = label p i := by
    apply (Bivariate.eq_iff (analytic_scalar (z := p) i (odd_analytic _ _)) (pick_analytic i _)).mpr
    filter_upwards with z
    simp [oddMode,pick]
  rw [e,e,f,f,one_mul,mul_one,mul_one] at hh
  exact ⟨a,b,c,d,sub_eq_iff_eq_add'.mp hh⟩

end Circular
end Transnormal
end Heat.Flows
