module

public import Heat.Flows.ShearContinueNormalize

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar} {B U : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

open Transnormal Quadratic
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}
  {a b : ℝ → ℝ} {x y p : Point} {ρ : ℝ}

namespace Directed
variable {F G : ℝ → ℝ} {J : Set ℝ} {t k : ℝ}

variable {δ d l : ℝ} {C D : ℝ → ℝ}

lemma unique (ho : IsOpen J) (hc : IsPreconnected J) (H : Clock a F J)
    (hG : AnalyticOnNhd ℝ G J) (hD : AnalyticOnNhd ℝ D J)
    (hg : ∀ x ∈ J, deriv G x * a x + k*G x = d)
    (hd : ∀ x ∈ J, deriv D x * a x + k*D x = d)
    (ht : t ∈ J) (he : G t = D t) : EqOn G D J := by
  let g (x : ℝ) := (G x-D x) * exp (k*F x)
  have hz (x) (hx : x ∈ J) : HasDerivAt g 0 x := by
    have h₁ := (hG _ hx).differentiableAt.hasDerivAt.sub (hD _ hx).differentiableAt.hasDerivAt
    have h₂ := ((H.analytic _ hx).differentiableAt.hasDerivAt.const_mul k).exp
    apply (h₁.mul h₂).congr_deriv
    have ha : a x ≠ 0 := fun h => one_ne_zero
      ((H.velocity _ hx).symm.trans (by rw [h,mul_zero]))
    apply mul_left_cancel₀ ha
    simp only [Pi.sub_apply]
    linear_combination exp (k*F x)*(hg x hx-hd x hx) +
      (G x-D x)*exp (k*F x)*k*H.velocity x hx
  intro x hx
  have h₀ := constant_on_interval ho hc hz _ hx _ ht
  simp only [g,he,sub_self,zero_mul] at h₀
  exact sub_eq_zero.mp ((mul_eq_zero.mp h₀).resolve_right (exp_pos _).ne')

end Directed
end Spatial
end Moving
end Heat.Flows
