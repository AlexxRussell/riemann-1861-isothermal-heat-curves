module

public import Heat.Flows.TranslateExpand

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


namespace Translation
variable {l m n z : ℝ → ℝ} {k d μ α β γ δ : ℝ} {v w : Coeff 4}

variable {P : Model}

lemma linear_factor (ho : IsOpen J) (hc : IsConnected J)
    (hl : AnalyticOnNhd ℝ l J) (he : ∀ s ∈ J, deriv (deriv l) s = 0) :
    ∃ r d : ℝ, ∀ s ∈ J, l s = r+d*s := by
  obtain ⟨x,hx⟩ := hc.nonempty
  have h (s) (hs : s ∈ J) := ho.is_const_of_deriv_eq_zero hc.isPreconnected
    (fun y hy => (hl y hy).deriv.differentiableAt.differentiableWithinAt) he hs hx
  have hd (s) (hs : s ∈ J) : HasDerivAt (fun z => l z - deriv l x*z) 0 s :=
    ((hl s hs).differentiableAt.hasDerivAt.fun_sub
      ((hasDerivAt_id' s).const_mul _)).congr_deriv (by rw [h s hs,mul_one,sub_self])
  refine ⟨l x-deriv l x*x,deriv l x,fun y hy => ?_⟩
  exact (sub_eq_iff_eq_add.mp (constant_on_interval ho hc.isPreconnected hd y hy x hx))

lemma shape_factor (P : Model) (ho : IsOpen J) (hc : IsConnected J)
    (hm : AnalyticOnNhd ℝ m J) (he : ∀ s ∈ J, deriv (deriv m) s = P.slope * deriv m s) :
    ∃ r d : ℝ, ∀ s ∈ J, m s = r + d*P.shape s := by
  obtain ⟨x,hx⟩ := hc.nonempty
  have hh (y) (hy : y ∈ J) :
      HasDerivAt (fun y => deriv m y / deriv P.shape y) 0 y := by
    refine (((hm y hy).deriv.differentiableAt.hasDerivAt.div
      (P.analytic y).deriv.differentiableAt.hasDerivAt (P.regular y))).congr_deriv ?_
    rw [he _ hy,P.equation]
    ring
  let d := deriv m x / deriv P.shape x
  have hd (s) (hs : s ∈ J) : HasDerivAt (fun z => m z - d*P.shape z) 0 s := by
    refine ((hm s hs).differentiableAt.hasDerivAt.fun_sub
      ((P.analytic s).differentiableAt.hasDerivAt.const_mul d)).congr_deriv ?_
    have he' : deriv m s / deriv P.shape s = d := constant_on_interval ho hc.isPreconnected hh s hs x hx
    exact sub_eq_zero.mpr ((div_eq_iff (P.regular s)).mp he')
  exact ⟨m x - d*P.shape x,d,fun y hy =>
    sub_eq_iff_eq_add.mp (constant_on_interval ho hc.isPreconnected hd y hy x hx)⟩

end Translation
end Transnormal
end Heat.Flows
