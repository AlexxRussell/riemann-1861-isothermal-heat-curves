module

public import Heat.Flows.FieldTest
public import Heat.Flows.SheetSeven

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fields
open Snapshot Thermal FiniteHeat Polynomial

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {a b : Scalar}
    {p : Point} {t : ℝ} {u v : ℝ → Scalar} {ho : IsOpen B} {hi : IsOpen I}

open Fixed

def rows (ho : IsOpen B) (hi : IsOpen I) (a b : Scalar) {k : ℕ}
    (e : Coeff k ≃ₗ[ℝ] space ho hi (fibres a b)) (r : I) (x : B) (d : Point) :
    Coeff k →ₗ[ℝ] Coeff 3 :=
  (sample ho (fibres a b) x d 3).comp ((atTime ho hi (fibres a b) r).comp e.toLinearMap)

def linearTest (ho : IsOpen B) (a b : Scalar) (hi : IsOpen I) (n : ℕ) :=
  ∃ (k : ℕ) (_ : k ≤ n) (e : Coeff k ≃ₗ[ℝ] space ho hi (fibres a b)), ∀ r : I,
    globally B a b I ↔ ∃ c : Coeff k, ∀ x : B, ∀ d, direction a b x d →
      rows ho hi a b e r x d c ≠ 0

/-- One coefficient vector works at all spatial points and all
projective directions. The three rows use the gradients of f, Δf
and Δ²f at a single time. -/
theorem linear_test (h : Chart B a b) (hi : IsOpen I) (hj : IsPreconnected I)
    (hr : ∀ x ∈ B, ∀ v, direction a b x v → small B (fibres a b) I x v 3)
    {n : ℕ} (hf : FiniteDimensional ℝ (space h.dom hi (fibres a b)) ∧
      Module.finrank ℝ (space h.dom hi (fibres a b)) ≤ n) : linearTest h.dom a b hi n := by
  let := hf.1
  let e := coord ↥(space h.dom hi (fibres a b))
  refine ⟨_,hf.2,e.symm,fun r => ?_⟩
  rw [sample_range h hi hj r hr]
  constructor
  · rintro ⟨f,hf⟩
    refine ⟨e f,?_⟩
    simp only [rows,LinearMap.comp_apply,LinearEquiv.coe_toLinearMap,LinearEquiv.symm_apply_apply]
    exact hf
  rintro ⟨c,hc⟩
  exact ⟨e.symm c,hc⟩

open TwoSheet

/-- Any genuine change of the Gram matrix reduces existence to a
finite-dimensional linear test, with the smaller count if the
matrices differ only by scale. -/
theorem changed_metric (h : Chart B a b) (hc : IsPreconnected B)
    (hi : IsOpen I) (hj : IsPreconnected I) (ht : I.Nonempty)
    (hr : ∀ z ∈ B, ∀ v, direction a b z v → small B (fibres a b) I z v 3)
    (hz : ∀ z ∈ B, ∀ d, ¬ Z₀ B (fibres a b) I a b z d)
    (hb : ∀ z ∈ B, ¬ B₁ B (fibres a b) I a b z)
    {x y : Point} (hx : x ∈ B) (hy : y ∈ fibre a b B x) (hn : gram a b x ≠ gram a b y) :
    linearTest h.dom a b hi 13 ∧ (proportional B (fibres a b) a b → linearTest h.dom a b hi 7) := by
  have h₇ (hp : proportional B (fibres a b) a b) :=
    seven h hc hx hi hj ht hr (hz _ hx) (hb _ hx) hp hy hn
  refine ⟨linear_test h hi hj hr ?_,fun hp => linear_test h hi hj hr (h₇ hp)⟩
  by_cases hq : proportional B (fibres a b) a b
  · exact ⟨(h₇ hq).1,(h₇ hq).2.trans (by decide)⟩
  unfold proportional at hq
  push Not at hq
  obtain ⟨z,hz',w,hw,he,hneq⟩ := hq
  exact thirteen h hc hz' hi hj ht hr (hz _ hz') (y := w)
    ⟨hw,pair_eq_iff.mp (Eq.symm he)⟩ (fun ⟨_,h⟩ => hneq _ h)

end Fields
end Heat.Flows
