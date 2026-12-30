module

public import Heat.Flows.SheetJet
public import Heat.Flows.FieldObserve

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace TwoSheet
open Heat.Helmholtz.Fiber.Order Heat.Flows.Bivariate

variable {p : Labels} {f g : germs p}

open Fields

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {A : Module.End ℝ V}

/-- An analytic germ encodes each spatial field. -/
structure Model (V : Type*) [AddCommGroup V] [Module ℝ V] (p : Labels) where
  expr : V → germs p
  add : ∀ f g, expr (f+g) = expr f + expr g
  scale : ∀ (r : ℝ) f, expr (r • f) = scalar p r * expr f
  separates : ∀ f, expr f = 0 → f = 0

theorem full (e : Model V p) (s : Rows p) (hr : evaluate p s.res ≠ 0)
    (h : ∀ v, Pair s (e.expr v) (e.expr (A v)))
    (S : Submodule ℝ V) (ha : ∀ v ∈ S, A v ∈ S)
    (hz : ∀ v ∈ S, datum s.toSystem (e.expr v) = 0) :
    ∀ v ∈ S, v = 0 := by
  have hj (n : ℕ) : ∀ v ∈ S, Jet (vanish p n) (e.expr v) := by
    induction n with
    | zero =>
      intro v hv
      exact (h v).first hr (hz v hv) (congrFun (hz _ (ha v hv)) 0)
    | succ n ih =>
      intro v hv
      exact (h v).next (ih v hv) (ih _ (ha v hv)) (unit_of_ne hr)
  exact fun v hv => e.separates v (separated _ fun n => (hj n v hv).value)

/-- Four numbers determine a field on any invariant subspace, provided
the observations vanish on the entire subspace. -/
def observation (e : Model V p) (s : Rows p) (hr : evaluate p s.res ≠ 0)
    (h : ∀ v, Pair s (e.expr v) (e.expr (A v))) : Observation A 4 where
  read :=
    { toFun := fun v => datum s.toSystem (e.expr v)
      map_add' := by intro x y; rw [e.add,datum_add]
      map_smul' := by intro c x; rw [e.scale,datum_scale]; rfl }
  detects := full e s hr h

end TwoSheet
end Heat.Flows
