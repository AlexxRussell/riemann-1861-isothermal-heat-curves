module

public import Heat.Flows.EqualProbe

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fields
open Snapshot Thermal FiniteHeat Polynomial

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {a b : Scalar}
    {p : Point} {t : ℝ} {u v : ℝ → Scalar} {ho : IsOpen B} {hi : IsOpen I}

open Fixed EqualMetric TimeSpace
variable {m : ℕ} {d : Point}

def sample (ho : IsOpen B) (E : Point → Point → Prop) (x : B) (d : Point) (m : ℕ) :
    core ho E →ₗ[ℝ] (Fin m → ℝ) :=
  LinearMap.pi fun j => (probe ho E x d).comp (generator ho E ^ j.val)

lemma sample_apply (r : I) (x : B) (hu : solves B E I u) (j : Fin m) :
    sample ho E x d m (atTime ho hi E r (asField ho hi hu)) j =
      signal (timeLap^[j.val] u) I x d r := by
  rw [sample,LinearMap.pi_apply,LinearMap.comp_apply,←atTime_power,D_power]
  change gradient (extend B (view B ((timeLap^[j.val] u) r))) x ⬝ᵥ d = _
  have hh : extend B (view B ((timeLap^[j.val] u) r)) =ᶠ[𝓝 x.val] (timeLap^[j.val] u) r :=
    (ho.eventually_mem x.property).mono fun _ hy => extend_mem _ hy
  rw [grad_congr hh]
  rfl

/-- A pointwise directional rank bound suffices. The measurement
uses only one time slice and the first m spatial iterates. -/
theorem sample_test (hj : IsPreconnected I) (r : I) (x : B) (hu : solves B E I u)
    (hh : small B E I x d m) :
    (∃ t ∈ I, value u x d t ≠ 0) ↔
      sample ho E x d m (atTime ho hi E r (asField ho hi hu)) ≠ 0 := by
  let W := traces B E I x d
  have hw : closed W := invariant ho hi x.property
  let f : W := ⟨_,trace_mem hu x d⟩
  have hf : (∃ t ∈ I, value u x d t ≠ 0) ↔ f ≠ 0 := by
    constructor
    · rintro ⟨s,hs,hn⟩ he
      exact hn (congrFun (congrArg Subtype.val he) ⟨s,hs⟩)
    intro h
    by_contra! h'
    exact h (Subtype.ext (funext fun s => h' s s.property))
  rw [hf]
  have hjt (j : Fin m) :
      sample ho E x d m (atTime ho hi E r (asField ho hi hu)) j = ((hw.D ^ j.val) f).val r := by
    rw [sample_apply,power ho hi x.property hu hw (f := f) (d := d) rfl]
  constructor
  · intro hn hz
    apply hn
    let : FiniteDimensional ℝ W := hh.1
    have hl := (minimal_degree hw hi hj r.property).trans_le hh.2
    apply jet_injective hw hi hj r.property (minpoly.monic (LinearMap.isIntegral hw.D))
      (minpoly.aeval ℝ hw.D)
    rw [map_zero]
    funext j
    have he := hjt ⟨j.val,lt_of_lt_of_le j.isLt hl⟩
    rw [hz] at he
    change TimeSpace.extension I ((hw.D ^ j.val) f).val r = 0
    rw [inside r.property]
    exact he.symm
  intro hs he
  apply hs
  funext j
  rw [hjt,he,map_zero]
  rfl

end Fields
end Heat.Flows
