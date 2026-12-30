module

public import Heat.Flows.ShearSpatialLevels

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar} {B U : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

/-- A fixed Cartesian translation acts on both labels and maps every
analytic function constant on the connected arcs to another such function. -/
structure Projects (B : Set Point) (r s : Scalar) (v : Point) : Prop where
  ne : v ≠ 0
  first : ∃ y ∈ B, D v r y ≠ 0
  second : ∃ y ∈ B, D v s y ≠ 0
  action : ∀ f : Scalar, AnalyticOnNhd ℝ f B → basicOnArcs r s B f → basicOnArcs r s B (D v f)

lemma acts {v : Point} (hd : IsOpen B) (hx : o ∈ B) (hf : AnalyticAt ℝ f o)
    (hn : (space o).walk (coefficients o v) (germ hf) ≠ 0) :
    ∃ y ∈ B, D v f y ≠ 0 := by
  by_contra! h
  rw [direction_germ] at hn
  exact hn ((germ_zero _).mpr ((hd.eventually_mem hx).mono h))

lemma along_arcs {v : Point} (hd : IsOpen B) (hc : IsPreconnected B) (hx : o ∈ B)
    (hr : AnalyticOnNhd ℝ r B) (hs : AnalyticOnNhd ℝ s B)
    (hg : ∀ x ∈ B, regular r s x) (hf : AnalyticOnNhd ℝ f B)
    (ht : (space o).fibre (germ (hr _ hx)) (germ (hs _ hx))
      ((space o).walk (coefficients o v) (germ (hf _ hx))) = 0) :
    basicOnArcs r s B (D v f) := by
  rw [direction_germ,fibre,Null.tangent_germ,germ_zero] at ht
  have ha : AnalyticOnNhd ℝ (D v f) B := fun y hy => anaD (hf y hy) v
  have hz : AnalyticOnNhd ℝ (Z r s (D v f)) B :=
    fun y hy => anaZ (hr _ hy) (hs _ hy) (ha _ hy)
  have he : EqOn (Z r s (D v f)) (fun _ => 0) B :=
    hz.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hx ht
  intro p hp
  have hh : RegularArc r s B p := ⟨hd,hp,hr,hs,fun _ hy => hg _ (on_arc hy).1⟩
  have hq := hh.constant (f := D v f) (fun _ hy => ha _ (on_arc hy).1)
    (fun _ hy => he (on_arc hy).1)
  exact fun _ hy _ hz => (hq _ hy).trans (hq _ hz).symm

end Spatial

end Moving
end Heat.Flows
