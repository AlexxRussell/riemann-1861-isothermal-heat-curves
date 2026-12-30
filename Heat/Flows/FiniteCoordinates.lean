module

public import Heat.Flows.FiniteSpatial

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace FiniteHeat
open Snapshot Heat.Helmholtz Quadratic Thermal
open scoped ContDiff

variable {B : Set Point} {I : Set ℝ} {a b f g : Scalar} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {t : ℝ} {n : ℕ}

variable {ho : IsOpen B}

abbrev Coeff (n : ℕ) := Fin n → ℝ

/-- Change coordinates on the spatial subspace to obtain a bounded operator.
All restrictions below have the topology of pointwise convergence. -/
def matrix (e : core ho E ≃ₗ[ℝ] Coeff n) : Coeff n →L[ℝ] Coeff n :=
  LinearMap.toContinuousLinearMap
    (e.toLinearMap.comp ((generator ho E).comp e.symm.toLinearMap))

lemma matrix_apply (e : core ho E ≃ₗ[ℝ] Coeff n) (v : Coeff n) :
    e.symm (matrix e v) = generator ho E (e.symm v) := e.symm_apply_apply _

def field (e : core ho E ≃ₗ[ℝ] Coeff n) : Coeff n →ₗ[ℝ] Scalar :=
  (extend B).comp ((core ho E).subtype.comp e.symm.toLinearMap)

lemma field_eq (e : core ho E ≃ₗ[ℝ] Coeff n) (v : Coeff n) :
    field e v = extend B (e.symm v) := rfl

lemma field_at (e : core ho E ≃ₗ[ℝ] Coeff n) (v : Coeff n) (x : B) :
    field e v x = (e.symm v).val x := extend_mem _ x.property

lemma field_stable (e : core ho E ≃ₗ[ℝ] Coeff n) (v : Coeff n) :
    stable B E (field e v) := core_stable _

lemma field_lap (e : core ho E ≃ₗ[ℝ] Coeff n) (v : Coeff n) {x : Point} (hx : x ∈ B) :
    laplacian (field e v) x = field e (matrix e v) x := by
  rw [field_at e _ ⟨x,hx⟩,matrix_apply]
  rfl


/-- Pointwise differentiability suffices for differentiation in the finite
coefficient space, even if the spatial domain is unbounded. -/
lemma recover_derivative (e : core ho E ≃ₗ[ℝ] Coeff n)
    {w : ℝ → Coeff n} {v : Coeff n}
    (h : ∀ x : B, HasDerivAt (fun s => field e (w s) x) (field e v x) t) :
    HasDerivAt w v t := by
  let : FiniteDimensional ℝ (core ho E) := FiniteDimensional.of_injective e.toLinearMap e.injective
  have hh : Tendsto (fun s => e.symm (slope w t s)) (𝓝[≠] t) (𝓝 (e.symm v)) := by
    apply tendsto_subtype_rng.mpr
    apply tendsto_pi_nhds.mpr
    intro x
    have hw : (fun s => (e.symm (slope w t s)).val x) = slope (fun s => field e (w s) x) t := by
      funext s
      rw [slope_def_module,slope_def_module,map_smul,map_sub,field_at,field_at]
      rfl
    rw [hw,← field_at]
    exact hasDerivAt_iff_tendsto_slope.mp (h x)
  apply hasDerivAt_iff_tendsto_slope.mpr
  have he : Continuous e := e.toContinuousLinearEquiv.continuous
  simpa only [Function.comp_def,LinearEquiv.apply_symm_apply] using
    (he.tendsto _).comp hh

theorem coefficients (e : core ho E ≃ₗ[ℝ] Coeff n)
    (hi : IsOpen I) (h : solves B E I u) :
    ∃ w : ℝ → Coeff n, (∀ t ∈ I, EqOn (u t) (field e (w t)) B) ∧
      ∀ t ∈ I, HasDerivAt w (matrix e (w t)) t := by
  classical
  let w := fun t => if ht : t ∈ I then
      e ⟨view B (u t),(mem_core ho).mpr (h.slice ho hi ht)⟩ else 0
  have he (t) (ht : t ∈ I) : EqOn (u t) (field e (w t)) B := by
    intro x hx
    simp only [w,dite_eq_left ht,field_eq,LinearEquiv.symm_apply_apply,extend_mem _ hx]
    rfl
  refine ⟨w,he,fun t ht => recover_derivative e ?_⟩
  intro x
  have hh := lap_congr ((he t ht).eventuallyEq_of_mem (ho.mem_nhds x.property))
  rw [← field_lap e _ x.property,← hh]
  exact (h.1.heat _ ht _ x.property).2.congr_of_eventuallyEq
    ((hi.eventually_mem ht).mono fun s hs => (he s hs x.property).symm)

end FiniteHeat
end Heat.Flows
