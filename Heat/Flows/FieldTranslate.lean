module

public import Heat.Flows.FieldData
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fields
open Snapshot Thermal FiniteHeat Polynomial

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {a b : Scalar}
    {p : Point} {t : ℝ} {u v : ℝ → Scalar} {ho : IsOpen B} {hi : IsOpen I}

variable {P : ℝ[X]}

theorem translated (hu : solves B E univ u) (I : Set ℝ) (c : ℝ) :
    solves B E I (fun s => u (s+c)) := by
  let T := fun z : ℝ × Point => (z.1+c,z.2)
  have hT (z) : ContinuousAt T z := by unfold T; fun_prop
  refine ⟨⟨?_,?_,?_,?_⟩,fun s _ => hu.2 (s+c) (mem_univ _)⟩
  · intro s _ x hx
    obtain ⟨h₁,h₂⟩ := hu.1.heat (s+c) (mem_univ _) x hx
    exact ⟨h₁,h₂.comp_add_const s c⟩
  · intro s _ x hx
    exact ContinuousAt.comp (f := T) (x := (s,x)) (hu.1.field (s+c) (mem_univ _) x hx) (hT (s,x))
  · intro s _ x hx i
    exact ContinuousAt.comp (f := T) (x := (s,x)) (hu.1.grad (s+c) (mem_univ _) x hx i) (hT (s,x))
  · intro s _ x hx
    exact ContinuousAt.comp (f := T) (x := (s,x)) (hu.1.lap (s+c) (mem_univ _) x hx) (hT (s,x))

theorem allTime (r : I) (he : aeval (D ho hi E) P = 0) :
    aeval (D ho isOpen_univ E) P = 0 := by
  apply LinearMap.ext
  intro f
  obtain ⟨u,hu,rfl⟩ := represent f
  apply Subtype.ext
  funext s
  have hs : atTime ho isOpen_univ E s (asField ho isOpen_univ hu) =
      atTime ho hi E r (asField ho hi (translated hu I (s.val-r.val))) := by
    apply Subtype.ext
    change view B (u s) = view B (u (r.val+(s.val-r.val)))
    congr 2
    ring
  change (atTime ho isOpen_univ E s (aeval (D ho isOpen_univ E) P (asField ho isOpen_univ hu))).val = 0
  rw [atTime_polynomial,hs,←atTime_polynomial,he,LinearMap.zero_apply,map_zero]
  rfl

end Fields
end Heat.Flows
