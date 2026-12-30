module

public import Heat.Flows.TrackNecessary
public import Heat.Flows.ConnectionWitness

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}


namespace Connection


namespace Jet
variable {B U : Set Point} {a b : Scalar} {x : Point}
    {A H : Labels → Point} {W V : Labels → Labels}



open FiniteHeat Reduced Heat.Helmholtz
variable {E : Point → Point → Prop} {g : Scalar} {I : Set ℝ} {s t : ℝ} {u : ℝ → Scalar}

open Snapshot
variable {l m : Scalar}

theorem marked (h : LineChart U a b A H W V) (hx : x ∈ U) (hu : U ⊆ B)
    (sys : System B I l m u) (hi : IsPreconnected I)
    (ht : Transfer B U l m a b)
    (ha : AnalyticAt ℝ A (pair a b x)) (hh : AnalyticAt ℝ H (pair a b x))
    (hw : AnalyticAt ℝ W (pair a b x)) (hv : AnalyticAt ℝ V (pair a b x))
    (hn : H (pair a b x) 2 ≠ 0)
    (he : ¬ ∃ r : ℝ, gram a b x = r • H (pair a b x)) : Marked B l m x := by
  have ht' := ht U Subset.rfl _ Six.Pencil.Fits.full
  have hpatch : Patch B U (arcs B l m) a b A H W V :=
    ⟨h,hu,(ht U Subset.rfl _ Six.Pencil.Fits.arc).lower⟩
  have hs : solves B (arcs B l m) I u :=
    ⟨sys.heat,fun _ hy => arcs_iff.mpr (sys.basic _ hy)⟩
  have hd := analytic_normalized hh hv hn
  have hl := analytic_evolution ha hw hd
  have hr := Connection.regular hd hl (Flat.regular_symbol h hx hd hl hn he)
  have hn' := (analyticAt_pi_iff.mp hh 2).continuousAt.eventually_ne hn
  exact witness h hx hu sys.toChart ht'.upper hn' hr
    (necessary hpatch hx sys.dom hn' hr sys.time hi hs (sys.spans x (hu hx)))

end Jet

end Connection
end Field
end Spectral
end Heat.Flows
