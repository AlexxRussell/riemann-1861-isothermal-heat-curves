module

public import Heat.Flows.FiniteKrylov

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

variable {A : Coeff n →L[ℝ] Coeff n} {v : Coeff n} {S : Submodule ℝ (Coeff n)}

variable {ho : IsOpen B} {p : Point}

/-- At any fixed spatial point the gradient depends linearly on the coefficients. -/
def grad (e : core ho E ≃ₗ[ℝ] Coeff n) (hp : p ∈ B) : Coeff n →ₗ[ℝ] Point where
  toFun w := gradient (field e w) p
  map_add' v w := by
    have hv := ((field_stable e v).spatial.1 p hp).differentiableAt
    have hw := ((field_stable e w).spatial.1 p hp).differentiableAt
    rw [map_add]
    change gradient (fun x => field e v x + field e w x) p = _
    simpa only [one_mul,add_zero,one_smul] using grad_affine hv hw 1 1 0
  map_smul' c v := by
    have hv := ((field_stable e v).spatial.1 p hp).differentiableAt
    rw [map_smul]
    change gradient (fun x => c * field e v x) p = c • gradient (field e v) p
    simpa only [zero_mul,zero_smul,add_zero] using grad_affine hv hv c 0 0

lemma field_iterate (e : core ho E ≃ₗ[ℝ] Coeff n) (v : Coeff n) (i : ℕ) :
    EqOn (laplacian^[i] (field e v)) (field e ((matrix e ^ i) v)) B := by
  induction i with
  | zero => rw [pow_zero];exact fun _ _ => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',pow_succ']
    intro x hx
    exact (lap_congr (ih.eventuallyEq_of_mem (ho.mem_nhds hx))).trans (field_lap e _ hx)

theorem gradient_span (e : core ho E ≃ₗ[ℝ] Coeff n) (v : Coeff n)
    (hi : IsOpen I) (hn : I.Nonempty) (hp : p ∈ B) :
    Submodule.span ℝ ((fun t => gradient (flow e v t) p) '' I) =
    Submodule.span ℝ ((fun i : ℕ => gradient (laplacian^[i] (field e v)) p) '' Iio n) := by
  have hh := congrArg (Submodule.map (grad e hp)) (orbit_span (matrix e) v hi hn)
  rw [chain,Submodule.map_span,Submodule.map_span,image_image,image_image] at hh
  refine hh.trans ?_
  have he (i : ℕ) :
      (grad e hp) ((matrix e ^ i) v) = gradient (laplacian^[i] (field e v)) p :=
    (grad_congr ((field_iterate e v i).eventuallyEq_of_mem (ho.mem_nhds hp))).symm
  simp_rw [he]

theorem spanning_iff (e : core ho E ≃ₗ[ℝ] Coeff n) (v : Coeff n)
    (hi : IsOpen I) (hn : I.Nonempty) (hp : p ∈ B) :
    Spanning (flow e v) I p ↔ Module.finrank ℝ
      (Submodule.span ℝ ((fun i : ℕ => gradient (laplacian^[i] (field e v)) p) '' Iio n)) = 2 := by
  rw [Spanning,gradient_span e v hi hn hp]


/-- Equality for all times reduces to equality of n spatial jets. -/
theorem same_fibre (e : core ho E ≃ₗ[ℝ] Coeff n) (v : Coeff n)
    (hi : IsOpen I) (hn : I.Nonempty) {x y : Point} (hx : x ∈ B) (hy : y ∈ B) :
    (∀ t ∈ I, flow e v t x = flow e v t y) ↔
    ∀ i < n, (laplacian^[i] (field e v)) x = (laplacian^[i] (field e v)) y := by
  let U := LinearMap.ker (((LinearMap.proj x : Scalar →ₗ[ℝ] ℝ).comp (field e)) -
      ((LinearMap.proj y : Scalar →ₗ[ℝ] ℝ).comp (field e)))
  have hh (c : Coeff n) : c ∈ U ↔ field e c x = field e c y := by
    change field e c x - field e c y = 0 ↔ _
    exact sub_eq_zero
  have ht : (∀ t ∈ I, flow e v t x = flow e v t y) ↔
      Submodule.span ℝ (evolve (matrix e) v '' I) ≤ U := by
    rw [Submodule.span_le]
    constructor
    · rintro h _ ⟨s,hs,rfl⟩
      exact (hh _).mpr (h s hs)
    exact fun h s hs => (hh _).mp (h (mem_image_of_mem _ hs))
  rw [ht,orbit_span _ _ hi hn,chain,Submodule.span_le]
  constructor
  · intro h i hi'
    rw [field_iterate e v i hx,field_iterate e v i hy]
    exact (hh _).mp (h ⟨i,hi',rfl⟩)
  rintro h _ ⟨i,hi',rfl⟩
  apply (hh _).mpr
  rw [← field_iterate e v i hx,← field_iterate e v i hy]
  exact h i hi'

/-- The full-fibre constraint can be imposed after solving the connected
problem. It amounts to linear equations on the initial coefficients. -/
theorem descends_iff (e : core ho E ≃ₗ[ℝ] Coeff n) (v : Coeff n)
    (hi : IsOpen I) (hn : I.Nonempty) (R : Point → Point → Prop) :
    (∀ t ∈ I, descends B R (flow e v t)) ↔
      ∀ i < n, descends B R (laplacian^[i] (field e v)) := by
  constructor
  · intro h i hi' x hx y hy hr
    exact (same_fibre e v hi hn hx hy).mp (fun t ht => h t ht _ hx _ hy hr) i hi'
  intro h t ht x hx y hy hr
  exact (same_fibre e v hi hn hx hy).mpr (fun i hi' => h i hi' _ hx _ hy hr) t ht

theorem exists_spanning (e : core ho E ≃ₗ[ℝ] Coeff n) (hi : IsOpen I)
    (hc : IsPreconnected I) (hn : I.Nonempty) :
    (∃ u, solves B E I u ∧ ∀ p ∈ B, Spanning u I p) ↔
    ∃ v : Coeff n, ∀ p ∈ B, Module.finrank ℝ
      (Submodule.span ℝ ((fun i : ℕ => gradient (laplacian^[i] (field e v)) p) '' Iio n)) = 2 := by
  constructor
  · rintro ⟨u,hu,h⟩
    obtain ⟨v,hv,_⟩ := (classification e hi hc hn).mp hu
    exact ⟨v,fun x hx => (spanning_iff e v hi hn hx).mp ((hv.spans ho hx).mp (h x hx))⟩
  rintro ⟨v,hv⟩
  exact ⟨_,flow_solves e v hi,fun x hx => (spanning_iff e v hi hn hx).mpr (hv x hx)⟩

end FiniteHeat
end Heat.Flows
