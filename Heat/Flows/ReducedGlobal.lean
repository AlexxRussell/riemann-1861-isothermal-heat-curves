module

public import Heat.Flows.ReducedEquations
public import Heat.Flows.Descent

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

def remainder (A H : Labels → Point) (W V : Labels → Labels) (p : Labels) : Residual p :=
  ((normalized H V).coeff p).Rop ((evolution A W (normalized H V)).coeff p)

namespace Patch

theorem at_regular (h : Patch B U E a b A H W V) (hx : x ∈ U)
    (ho : IsOpen B) (hc : IsPreconnected B)
    (hn : ∀ᶠ z in 𝓝 (pair a b x), H z 2 ≠ 0)
    (hd : Analytic (normalized H V) (pair a b x))
    (hl : Analytic (evolution A W (normalized H V)) (pair a b x)) {r : ℕ}
    (hr : Active ((normalized H V).coeff (pair a b x)) (remainder A H W V (pair a b x)) r) :
    FiniteDimensional ℝ (core ho E) ∧ Module.finrank ℝ (core ho E) ≤ 2*r := by
  obtain ⟨e,rep⟩ := h.realization hx hc ho
  have laws (v : core ho E) :
      ((normalized H V).coeff (pair a b x)).transverse (e.expr v) = 0 ∧
      e.expr (generator ho E v) = ((evolution A W (normalized H V)).coeff (pair a b x)).op
        (e.expr v) := by
    obtain ⟨F,hf,he,ef⟩ := rep v
    obtain ⟨G,hg,hk,eg⟩ := rep (generator ho E v)
    rw [ef,eg]
    exact h.equations hx v hf he hg hk hn hd hl
  exact finite_type hr e (generator ho E) (fun v => (laws v).1) (fun v => (laws v).2)

/-- A nonzero reduced commutator in any definite analytic patch bounds
the entire spatial space on the connected domain. It may vanish at the
mark. No connectedness of the full label fibres is required. -/
theorem definite (h : Patch B U E a b A H W V) (hp : p ∈ pair a b '' U)
    (ho : IsOpen B) (hc : IsPreconnected B)
    (ha : AnalyticAt ℝ A p) (hh : AnalyticAt ℝ H p)
    (hw : AnalyticAt ℝ W p) (hv : AnalyticAt ℝ V p)
    (he : (H p 1)^2 < H p 0 * H p 2) (hr : ¬ flat (remainder A H W V p)) :
    FiniteDimensional ℝ (core ho E) ∧ Module.finrank ℝ (core ho E) ≤ 6 := by
  have hd := analytic_normalized hh hv (last_ne he)
  have hl := analytic_evolution ha hw hd
  obtain ⟨r,hr⟩ := nearby hd.smooth (positive hd he) (hd.smooth.Rop hl.smooth) hr
  have hop := labels_open h.law.dom (fun _ hy => (h.law.first _ hy).contDiffAt)
    (fun _ hy => (h.law.second _ hy).contDiffAt) h.law.reg
  have hn : ∀ᶠ z in 𝓝 p, H z 2 ≠ 0 :=
    (analyticAt_pi_iff.mp hh 2).continuousAt.eventually_ne (last_ne he)
  obtain ⟨z,hz,⟨x,hx,rfl⟩,hd',hl',hn'⟩ := (hr.and_eventually ((hop.eventually_mem hp).and
    (hd.near.and (hl.near.and (eventually_eventually_nhds.mpr hn))))).exists
  obtain ⟨hfd,hb⟩ := h.at_regular hx ho hc hn' hd' hl' hz
  exact ⟨hfd,hb.trans (Nat.mul_le_mul_left 2 hz.order.2)⟩

end Patch

end Reduced
end Heat.Flows
