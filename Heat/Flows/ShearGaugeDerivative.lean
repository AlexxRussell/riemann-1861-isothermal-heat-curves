module

public import Heat.Flows.ShearGaugePrimitive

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

namespace Clock
variable (H : Clock a F J)
include H

lemma nonzero (ht : t ∈ J) : deriv F t ≠ 0 := by
  intro he
  have hx := H.velocity _ ht
  rw [he,zero_mul] at hx
  exact zero_ne_one hx

lemma second (ho : IsOpen J) (ht : t ∈ J) (ha : AnalyticAt ℝ a t) :
    deriv (deriv F) t * a t = -(deriv F t * deriv a t) := by
  have he : (fun x => deriv F x * a x) =ᶠ[𝓝 t] fun _ => 1 :=
    (ho.eventually_mem ht).mono H.velocity
  have hd := (H.analytic _ ht).deriv.differentiableAt.hasDerivAt.mul ha.differentiableAt.hasDerivAt
  exact eq_neg_of_add_eq_zero_left (hd.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq he))

end Clock

end Directed
end Spatial
end Moving
end Heat.Flows
