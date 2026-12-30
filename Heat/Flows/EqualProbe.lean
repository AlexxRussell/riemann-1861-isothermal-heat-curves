module

public import Heat.Flows.EqualLinear

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace EqualMetric
open Snapshot Heat.Helmholtz Heat.Helmholtz.Fiber Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b f g F G : Scalar} {x y d w : Point}


open Polynomial Fields Fixed
variable {E : Point → Point → Prop} {ho : IsOpen B} {r : Point} {P Q : ℝ[X]}

def probe (ho : IsOpen B) (E : Point → Point → Prop) (x : B) (r : Point) :
    core ho E →ₗ[ℝ] ℝ where
  toFun v := gradient (extend B v) x ⬝ᵥ r
  map_add' v z := by
    have hv := (core_stable v).spatial.1 _ x.property
    have hz := (core_stable z).spatial.1 _ x.property
    change gradient (extend B (v.val+z.val)) x ⬝ᵥ r = _
    rw [map_add]
    have he := grad_affine hv.differentiableAt hz.differentiableAt 1 1 0
    simp only [one_mul,add_zero,one_smul] at he
    change gradient (fun y => extend B v.val y + extend B z.val y) x ⬝ᵥ r = _
    rw [he,add_dotProduct]
  map_smul' c v := by
    have hv := (core_stable v).spatial.1 _ x.property
    change gradient (extend B (c • v.val)) x ⬝ᵥ r = _
    rw [map_smul]
    have he := grad_affine hv.differentiableAt hv.differentiableAt c 0 0
    simp only [zero_mul,add_zero,zero_smul] at he
    change gradient (fun y => c * extend B v.val y) x ⬝ᵥ r = _
    rw [he,smul_dotProduct]
    rfl

lemma slice_polynomial (hi : IsOpen I) (z : B) (r : Point) (t : I)
    {u : ℝ → Scalar} (hu : solves B E I u) (P : ℝ[X]) :
    probe ho E z r (aeval (generator ho E) P (atTime ho hi E t (asField ho hi hu))) =
      applied P u z t ⬝ᵥ r := by
  rw [←atTime_polynomial]
  change gradient (extend B ((aeval (Fields.D ho hi E) P (asField ho hi hu)).val t)) z ⬝ᵥ r = _
  rw [D_aeval]
  have h₀ : extend B (onDomain B I (response P u) t) =ᶠ[𝓝 z.val] response P u t :=
    (ho.eventually_mem z.property).mono fun _ hy => extend_mem _ hy
  rw [grad_congr h₀,(response_heat ho hi hu P).2 _ t.property _ z.property]

theorem probe_polynomial (hi : IsOpen I) (z : B) (r : Point) (t : I)
    (hf : FiniteDimensional ℝ (traces B E I z r)) :
    ∃ P : ℝ[X], P ≠ 0 ∧ ∀ v : core ho E,
      (∃ Q : ℝ[X], Q.Monic ∧ aeval (generator ho E) Q v = 0) →
      probe ho E z r (aeval (generator ho E) P v) = 0 := by
  let W := traces B E I z r
  let h := Fixed.invariant (E := E) (d := r) ho hi z.property
  let P := minpoly ℝ h.D
  refine ⟨P,(minpoly.monic (LinearMap.isIntegral h.D)).ne_zero,?_⟩
  rintro v ⟨Q,hQ,hv⟩
  obtain ⟨u,hu,he,_⟩ := orbit_exists t.val hQ hv
  have hu' : solves B E I u :=
    ⟨⟨fun s _ => hu.1.heat s (mem_univ _),fun s _ => hu.1.field s (mem_univ _),
      fun s _ => hu.1.grad s (mem_univ _),fun s _ => hu.1.lap s (mem_univ _)⟩,
      fun s _ => hu.2 s (mem_univ _)⟩
  have ht : atTime ho hi E t (asField ho hi hu') = v := Subtype.ext he
  let f : W := ⟨_,trace_mem hu' z r⟩
  rw [←ht,slice_polynomial,applied_eval ho hi z.property hu' h (f := f) (d := r) rfl P t,
    show aeval h.D P = 0 from minpoly.aeval ℝ h.D]
  rfl

end EqualMetric
end Heat.Flows
