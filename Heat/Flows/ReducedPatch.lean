module

public import Heat.Flows.ReducedOperator
public import Heat.Flows.FiniteFlow

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}

open FiniteHeat
variable {B U : Set Point} {a b : Scalar} {x : Point} {E : Point → Point → Prop} {I : Set ℝ}
    {A H : Labels → Point} {W V : Labels → Labels} {F G : Labels → ℝ} {ho : IsOpen B}

structure Patch (B U : Set Point) (E : Point → Point → Prop) (a b : Scalar)
    (A H : Labels → Point) (W V : Labels → Labels) : Prop where
  law : LineChart U a b A H W V
  sub : U ⊆ B
  desc : ∀ x ∈ U, ∀ y ∈ U, arcs U a b x y → E x y

namespace Patch

lemma basic (h : Patch B U E a b A H W V) {u : Scalar} (hu : spatial B E u) :
    basicOnArcs a b U u :=
  arcs_iff.mp fun _ hz _ hw hzw => hu.2 _ (h.sub hz) _ (h.sub hw) (h.desc _ hz _ hw hzw)

lemma factor (h : Patch B U E a b A H W V) (hx : x ∈ U) (v : core ho E) :
    ∃ F : Labels → ℝ, AnalyticAt ℝ F (pair a b x) ∧ extend B v =ᶠ[𝓝 x] F ∘ pair a b :=
  analytic_factor h.law.dom hx (h.law.first _ hx) (h.law.second _ hx) (h.law.reg _ hx)
    ((core_stable v).spatial.1 _ (h.sub hx)) (h.basic (core_stable v).spatial)

lemma recover (h : Patch B U E a b A H W V) (hx : x ∈ U) {P : Labels → Prop}
    (he : ∀ᶠ y in 𝓝 x, P (pair a b y)) : ∀ᶠ z in 𝓝 (pair a b x), P z :=
  recover_identity (h.law.first _ hx) (h.law.second _ hx) (h.law.reg _ hx) he

lemma separate (h : Patch B U E a b A H W V) (hx : x ∈ U)
    (hc : IsPreconnected B) (v : core ho E) (hf : AnalyticAt ℝ F (pair a b x))
    (he : extend B v =ᶠ[𝓝 x] F ∘ pair a b) (hz : Bivariate.atPoint hf = 0) : v = 0 := by
  have ht := pair_continuous (h.law.first _ hx).continuousAt (h.law.second _ hx).continuousAt
  have h0 : extend B v =ᶠ[𝓝 x] fun _ => 0 := he.trans (ht.eventually ((zero_iff hf).mp hz))
  have hv := (core_stable v).spatial.1.eqOn_of_preconnected_of_eventuallyEq
    analyticOnNhd_const hc (h.sub hx) h0
  apply Subtype.ext
  funext y
  exact (extend_mem v.val y.property).symm.trans (hv y.property)

end Patch

end Reduced
end Heat.Flows
