module

public import Heat.Flows.ObliqueSecond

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
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

variable {N : Relations}

local notation "z₀" => Heat.Weighted.Z
variable {G₀ : Labels → ℝ} {v q : Labels}

lemma Active.leading_ode (h : Active B b N) (hg : Polar.Branch B θ) (hx : x ∈ B) :
    deriv N.p (b x) ^ 2 = 2 * N.p (b x) * deriv (deriv N.p) (b x) :=
  sub_eq_zero.mp ((mul_eq_zero.mp (h.second_coefficients hg hx).1).resolve_left (h.leading _ hx))

lemma Active.rate_nonzero (h : Active B b N) (hg : Polar.Branch B θ) (hx : x ∈ B) :
    deriv N.p (b x) ≠ 0 := by
  rw [← h.rate hg hx]
  exact h.mix _ hx

lemma Active.flat_offset (h : Active B b N) (hg : Polar.Branch B θ) (hx : x ∈ B)
    (hz : N.t =ᶠ[𝓝 (b x)] 0) : N.offset (b x) = 0 := by
  have hs := (h.coefficients hg hx).2.1
  have hd : deriv N.t (b x) = 0 := by rw [hz.deriv_eq]; simp
  have ht : N.t (b x) = 0 := hz.self_of_nhds
  apply mul_left_cancel₀ (h.leading _ hx)
  unfold Relations.a₁ at hs
  unfold Relations.offset
  rw [hd,ht] at hs
  rw [hd]
  linear_combination hs

/-- This includes zeros of the inhomogeneous term. If the desired identity
fails even once, it forces the term to vanish on an open interval, where
the second coefficient comparison then forces the axial acceleration to vanish. -/
lemma Active.normal_rate (h : Active B b N) (hg : Polar.Branch B θ) (hx : x ∈ B) :
    2*N.n (b x) = deriv N.t (b x) := by
  by_contra hn
  have hs := h.smooth _ hx
  have hc : AnalyticAt ℝ (fun t => 2*N.n t - deriv N.t t) (b x) :=
    (analyticAt_const.mul hs.2.2.2.1).sub hs.2.1.deriv
  have ht : N.t =ᶠ[𝓝 (b x)] 0 := by
    have ha := (h.openLabel hx).recover (fun t => N.a₀ t = 0)
      ((h.dom.eventually_mem hx).mono fun _ hy => (h.coefficients hg hy).2.2)
    filter_upwards [ha,hc.continuousAt.eventually_ne (sub_ne_zero.mpr hn)] with t hh hv
    exact (mul_eq_zero.mp hh).resolve_right hv
  have hw : N.offset =ᶠ[𝓝 (b x)] 0 := by
    apply (h.openLabel hx).recover (fun t => N.offset t = 0)
    filter_upwards [h.dom.eventually_mem hx,
      (h.second _ hx).continuousAt.eventually (eventually_eventually_nhds.mpr ht)] with y hy he
    exact h.flat_offset hg hy he
  have he := (h.second_coefficients hg hx).2.1
  have hd : deriv N.t (b x) = 0 := by rw [ht.deriv_eq]; simp
  have hdw : deriv N.offset (b x) = 0 := by rw [hw.deriv_eq]; simp
  have ht' : N.t (b x) = 0 := ht.self_of_nhds
  have hw' : N.offset (b x) = 0 := hw.self_of_nhds
  have hl : N.l (b x) = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (h.leading _ hx)) (h.rate_nonzero hg hx))
    unfold Relations.b₁ at he
    rw [ht',hw',hd,hdw] at he
    linear_combination -he/6
  unfold Relations.offset at hw'
  rw [hl,mul_zero,sub_zero] at hw'
  exact hn (sub_eq_zero.mp hw')

end Oblique
end Circular
end Transnormal
end Heat.Flows
