module

public import Heat.Flows.TranslationSpeedExtend

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Heat.Helmholtz hiding speed
open Heat.Weighted
open Quadratic FiniteHeat
open Moving.Spatial (speed speed_analytic)
open scoped ContDiff

namespace Spatial
variable {B U : Set Point} {p x y o : Point} {ρ δ : ℝ} {a b f g : Scalar}
  {I : Set ℝ} {u : ℝ → Scalar} {k d : ℝ}

open Disk Transnormal.Translation.Conformal
variable {j : ℂ → ℂ} {C : ℂ}

lemma label_analytic (C : ℂ) (k : ℝ) (ha : AnalyticAt ℂ j (plane x)) :
    AnalyticAt ℝ (Transnormal.Translation.Conformal.label C k j) x :=
  real_analytic ((show Differentiable ℂ (symbol C k) from
    fun z => (symbol_deriv C k z).differentiableAt).analyticAt (j (plane x)) |>.comp ha)

lemma label_regular (hC : C ≠ 0) (hk : k ≠ 0)
    (ha : AnalyticAt ℂ j (plane x)) (hj : deriv j (plane x) ≠ 0) :
    gradient (Transnormal.Translation.Conformal.label C k j) x ≠ 0 := by
  have ht : AnalyticAt ℂ (symbol C k ∘ j) (plane x) :=
    (show Differentiable ℂ (symbol C k) from
      fun z => (symbol_deriv C k z).differentiableAt).analyticAt _ |>.comp ha
  have hd : deriv (symbol C k ∘ j) (plane x) ≠ 0 := by
    rw [((symbol_deriv C k _).comp (plane x) ha.differentiableAt.hasDerivAt).deriv]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hk)
      (symbol_nonzero hC _ _)) hj
  intro hn
  have hh := real_norm ht
  change gradient (realOf (symbol C k ∘ j)) x = 0 at hn
  rw [hn,zero_dotProduct] at hh
  exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hd) hh.symm

def potential (C : ℂ) (k d : ℝ) (j : ℂ → ℂ) : Scalar :=
  fun x => Transnormal.Translation.Conformal.label C k j x - d/k

lemma potential_analytic (C : ℂ) (k d : ℝ) (ha : AnalyticAt ℂ j (plane x)) :
    AnalyticAt ℝ (potential C k d j) x :=
  (label_analytic C k ha).sub analyticAt_const

lemma potential_regular (d : ℝ) (hC : C ≠ 0) (hk : k ≠ 0)
    (ha : AnalyticAt ℂ j (plane x)) (hj : deriv j (plane x) ≠ 0) :
    gradient (potential C k d j) x ≠ 0 := by
  let F := fun t : ℝ => t-d/k
  let g := Transnormal.Translation.Conformal.label C k j
  have ht : HasDerivAt F 1 (g x) := (hasDerivAt_id' _).sub_const _
  change gradient (F ∘ g) x ≠ 0
  rw [grad_scalar (label_analytic C k ha).differentiableAt ht.differentiableAt,ht.deriv,one_smul]
  exact label_regular hC hk ha hj

end Spatial
end TranslationODE
end Heat.Flows
