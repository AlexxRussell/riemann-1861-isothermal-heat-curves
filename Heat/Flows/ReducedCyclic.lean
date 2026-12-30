module

public import Heat.Flows.CyclicWitness
public import Heat.Flows.ReducedDichotomy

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

namespace Patch
open Snapshot

variable {u : ℝ → Scalar}

theorem chart (h : Patch B U E a b A H W V) : Chart U a b :=
  ⟨h.law.dom,fun _ hy => (h.law.first _ hy).contDiffAt,fun _ hy =>
    (h.law.second _ hy).contDiffAt,h.law.reg⟩

def HasWitness (B : Set Point) (E : Point → Point → Prop) (x : Point) (k : ℕ) :=
  ∃ d ≤ k, ∃ (c : FiniteHeat.Coeff d) (hk : 2 ≤ d) (H : Point → FiniteHeat.Coeff d), Cyclic.Witness B E x d c hk H

lemma bounded (h : Patch B U E a b A H W V) (hx : x ∈ U)
    (ho : IsOpen B) {k : ℕ} (hb : FiniteDimensional ℝ (core ho E) ∧
      Module.finrank ℝ (core ho E) ≤ k) (hi : IsOpen I) (hj : IsPreconnected I)
    (hu : solves B E I u) (hs : Spanning u I x) : HasWitness B E x k := by
  let := hb.1
  obtain ⟨d,hd,hh⟩ := Cyclic.witness h.chart h.sub h.desc hx ho hi hj hu hs
  exact ⟨d,hd.trans hb.2,hh⟩

/-- A mark may lie on an exceptional fibre. The nonvanishing test
may be made at a different point in the same patch. -/
theorem cyclic_definite (h : Patch B U E a b A H W V) (hx : x ∈ U) (hp : p ∈ pair a b '' U)
    (ho : IsOpen B) (hc : IsPreconnected B)
    (ha : AnalyticAt ℝ A p) (hh : AnalyticAt ℝ H p)
    (hw : AnalyticAt ℝ W p) (hv : AnalyticAt ℝ V p)
    (he : (H p 1)^2 < H p 0 * H p 2) (hr : ¬ flat (remainder A H W V p))
    (hi : IsOpen I) (hj : IsPreconnected I) (hu : solves B E I u) (hs : Spanning u I x) :
    HasWitness B E x 6 :=
  h.bounded hx ho (h.definite hp ho hc ha hh hw hv he hr) hi hj hu hs

theorem cyclic_active (h : Patch B U E a b A H W V) (hx : x ∈ U)
    (ho : IsOpen B) (hc : IsPreconnected B) {y : Point} (hy : y ∈ U)
    (hn : ∀ᶠ z in 𝓝 (pair a b y), H z 2 ≠ 0)
    (hd : Analytic (normalized H V) (pair a b y))
    (hl : Analytic (evolution A W (normalized H V)) (pair a b y)) {r : ℕ}
    (hr : Active ((normalized H V).coeff (pair a b y)) (remainder A H W V (pair a b y)) r)
    (hi : IsOpen I) (hj : IsPreconnected I) (hu : solves B E I u) (hs : Spanning u I x) :
    HasWitness B E x (2*r) ∧ 2*r ≤ 6 :=
  ⟨h.bounded hx ho (h.at_regular hy ho hc hn hd hl hr) hi hj hu hs,
    Nat.mul_le_mul_left 2 hr.order.2⟩

end Patch

end Reduced
end Heat.Flows
