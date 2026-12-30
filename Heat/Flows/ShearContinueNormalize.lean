module

public import Heat.Flows.ShearContinueIntegral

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

lemma normalize (ho : IsOpen J) (hc : IsPreconnected J)
    (ha : AnalyticOnNhd ℝ a J) (hC : AnalyticOnNhd ℝ C J)
    (hl : ∀ t ∈ J, deriv a t = a t * C t - k)
    (ht : t ∈ J) (hn : a t ≠ 0) (hm : d - k*l ≠ 0) :
    ∃ G, Parameter G J ∧ G t = l ∧ ∀ x ∈ J, deriv G x * a x + k * G x = d := by
  obtain ⟨D,hD⟩ := Surface.gauge ho hc ht hC
  have he := first_integral ho hc ha hD hl
  let m := (d-k*l)/(deriv D t*a t)
  let G := fun x => m*D x+(l-m*D t)
  have hz := mul_ne_zero (hD.positive _ ht).ne' hn
  have hm' : m ≠ 0 := div_ne_zero hm hz
  have hG : AnalyticOnNhd ℝ G J := fun _ hx =>
    (analyticAt_const.mul (hD.analytic _ hx)).add analyticAt_const
  have hd (x) (hx : x ∈ J) : deriv G x = m*deriv D x :=
    (((hD.analytic _ hx).differentiableAt.hasDerivAt.const_mul m).add_const _).deriv
  have hg : ∀ x ∈ J, deriv G x ≠ 0 :=
    fun _ hx => by rw [hd _ hx]; exact mul_ne_zero hm' (hD.positive _ hx).ne'
  refine ⟨G,⟨hG,hg,injective hc hG hg⟩,by simp [G],?_⟩
  intro x hx
  have ht' : m * (deriv D t*a t) = d-k*l := div_mul_cancel₀ _ hz
  rw [hd _ hx]
  unfold G
  linear_combination m*he x hx t ht + ht'

end Directed
end Spatial
end Moving
end Heat.Flows
