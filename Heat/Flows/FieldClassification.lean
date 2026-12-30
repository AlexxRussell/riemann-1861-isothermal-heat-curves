module

public import Heat.Flows.FieldTranslate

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

/-- The entire solution is determined by a single slice among all
classical solutions which descend on the specified equivalence classes. -/
theorem global_classification (hj : IsPreconnected I) (r : I) (hm : P.Monic)
    (he : aeval (D ho hi E) P = 0) (hu : solves B E I u) :
    ∃ v, solves B E univ v ∧ Agrees B I u v ∧
      (∀ s : ℝ, ∀ x ∈ B, AnalyticAt ℝ (Function.uncurry v) (s,x)) ∧
      ∀ w, solves B E univ w → EqOn (w r) (u r) B → Agrees B univ w v := by
  let f := asField ho hi hu
  let z := atTime ho hi E r f
  have hz : aeval (generator ho E) P z = 0 := by
    unfold z
    rw [←atTime_polynomial,he,LinearMap.zero_apply,map_zero]
  obtain ⟨v,hv,hv₀,ha⟩ := orbit_exists r.val hm hz
  have hv' : solves B E I v :=
    ⟨⟨fun s _ => hv.1.heat s (mem_univ _),fun s _ => hv.1.field s (mem_univ _),
      fun s _ => hv.1.grad s (mem_univ _),fun s _ => hv.1.lap s (mem_univ _)⟩,
      fun s _ => hv.2 s (mem_univ _)⟩
  have hfg : f = asField ho hi hv' := initial_injective hj r hm he (Subtype.ext hv₀.symm)
  refine ⟨v,hv,restrict_eq.mp (congrArg Subtype.val hfg),ha,?_⟩
  intro w hw hw₀
  have hwv : asField ho isOpen_univ hw = asField ho isOpen_univ hv :=
    initial_injective isPreconnected_univ ⟨r.val,mem_univ _⟩ hm (allTime r he)
      (Subtype.ext ((view_eq.mpr hw₀).trans hv₀.symm))
  exact restrict_eq.mp (congrArg Subtype.val hwv)

end Fields
end Heat.Flows
