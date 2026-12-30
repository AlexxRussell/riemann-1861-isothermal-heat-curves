module

public import Heat.Flows.FieldOrbit

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fields
open Snapshot Thermal FiniteHeat Polynomial

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {a b : Scalar}
    {p : Point} {t : ℝ} {u v : ℝ → Scalar} {ho : IsOpen B} {hi : IsOpen I}

variable {P : ℝ[X]} {z : core ho E}

def coord (V : Type*) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    V ≃ₗ[ℝ] Coeff (Module.finrank ℝ V) := (Module.finBasis ℝ V).equivFun

/-- Every admissible spatial cycle extends to all real times. -/
theorem orbit_exists (t : ℝ) (hm : P.Monic) (he : aeval (generator ho E) P z = 0) :
    ∃ v, solves B E univ v ∧ view B (v t) = z.val ∧
      ∀ s : ℝ, ∀ x ∈ B, AnalyticAt ℝ (Function.uncurry v) (s,x) := by
  obtain ⟨hz,hs⟩ := cycle hm he
  let S := cycleSpan (generator ho E) z P.natDegree
  let : FiniteDimensional ℝ S := finiteCycle _ _ _
  let e := coord ↥S
  let v := e ⟨z,hz⟩
  let w := evolve (mat e hs) v (-t)
  refine ⟨trajectory e hs w,trajectory_solves e hs w isOpen_univ,?_,
    fun s _ hx => trajectory_analytic e hs w s hx⟩
  have hw : evolve (mat e hs) w t = v := by
    simpa only [neg_neg] using FiniteHeat.inverse (mat e hs) v (-t)
  funext x
  change profile e (evolve (mat e hs) w t) x = z.val x
  rw [hw,profile_at]
  simp only [v,LinearEquiv.symm_apply_apply]

theorem range_eq (r : I) (hm : P.Monic) (he : aeval (D ho hi E) P = 0) :
    LinearMap.range (atTime ho hi E r) = LinearMap.ker (aeval (generator ho E) P) := by
  apply le_antisymm
  · rintro _ ⟨f,rfl⟩
    rw [LinearMap.mem_ker,←atTime_polynomial,he,LinearMap.zero_apply,map_zero]
  intro z hz
  obtain ⟨v,hv,hz',_⟩ := orbit_exists r.val hm (LinearMap.mem_ker.mp hz)
  have hv' : solves B E I v :=
    ⟨⟨fun s _ => hv.1.heat s (mem_univ _),fun s _ => hv.1.field s (mem_univ _),
      fun s _ => hv.1.grad s (mem_univ _),fun s _ => hv.1.lap s (mem_univ _)⟩,
      fun s _ => hv.2 s (mem_univ _)⟩
  exact ⟨asField ho hi hv',Subtype.ext hz'⟩

def initialData (hj : IsPreconnected I) (r : I) (hm : P.Monic)
    (he : aeval (D ho hi E) P = 0) :
    space ho hi E ≃ₗ[ℝ] LinearMap.ker (aeval (generator ho E) P) :=
  (LinearEquiv.ofInjective _ (initial_injective hj r hm he)).trans
    (LinearEquiv.ofEq _ _ (range_eq r hm he))

lemma initialData_apply (hj : IsPreconnected I) (r : I) (hm : P.Monic)
    (he : aeval (D ho hi E) P = 0) (f : space ho hi E) :
    (initialData hj r hm he f).val = atTime ho hi E r f := rfl

end Fields
end Heat.Flows
