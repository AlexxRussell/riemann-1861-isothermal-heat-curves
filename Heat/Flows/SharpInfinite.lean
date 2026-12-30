module

public import Heat.Flows.SharpScale
public import Heat.Flows.EqualInfinite

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


open Fields Fixed

def traceMap (ho : IsOpen B) (hi : IsOpen I) (E : Point → Point → Prop) (x : B) (d : Point) :
    space ho hi E →ₗ[ℝ] (I → ℝ) :=
  LinearMap.pi fun t => (EqualMetric.probe ho E x d).comp (atTime ho hi E t)

lemma trace_apply {u : ℝ → Scalar} (ho : IsOpen B) (hi : IsOpen I)
    (hx : x ∈ B) (hu : solves B E I u) (d : Point) :
    traceMap ho hi E ⟨x,hx⟩ d (asField ho hi hu) = signal u I x d := by
  funext t
  change gradient (extend B (onDomain B I u t)) x ⬝ᵥ d = _
  have hh : extend B (onDomain B I u t) =ᶠ[𝓝 x] u t :=
    (ho.eventually_mem hx).mono fun _ hy => extend_mem _ hy
  rw [grad_congr hh];rfl

theorem infinite_of_trace (ho : IsOpen B) (hi : IsOpen I) (hx : x ∈ B)
    (he : Six.Pencil.Fits B f g E) (ht : ¬ FiniteDimensional ℝ (traces B (fibres f g) I x d)) :
    ¬ FiniteDimensional ℝ (space ho hi E) := by
  have h : traces B (fibres f g) I x d ≤ LinearMap.range (traceMap ho hi E ⟨x,hx⟩ d) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,rfl⟩
    have hu' : solves B E I u :=
      ⟨hu.1,fun t ht p hp q hq hpq => hu.2 t ht p hp q hq (he.upper p hp q hq hpq)⟩
    exact ⟨_,trace_apply ho hi hx hu' d⟩
  intro hf
  exact ht (Submodule.finiteDimensional_of_le h)

theorem radial (ho : IsOpen B) (f : Scalar) : EqualMetric.Radial B f (Y (-1)) (Y (-1)) 4 := by
  have ha := (D.y_data (-1)).analytic
  refine ⟨ho,⟨fun _ _ => ha _,fun _ _ _ _ he => (pair_eq_iff.mp he).2⟩,ha,?_,?_,by norm_num⟩
  · intro y
    rw [(D.dy (-1)).grad,dot₃]
    simp [Y,D.y];ring
  intro y
  rw [(D.y_data (-1)).lap];ring

theorem infinite (ho : IsOpen B) (hi : IsOpen I) (ht : I.Nonempty) (hx : x ∈ B)
    (hr : regular f (Y (-1)) x) (he : Six.Pencil.Fits B f (Y (-1)) E) :
    ¬ FiniteDimensional ℝ (space ho hi E) := by
  obtain ⟨_,r,_,_,_,h⟩ := dual_pair hr
  exact infinite_of_trace ho hi hx he ((radial ho f).infinite hi ht hx h)

end Sharp
end Heat.Flows
