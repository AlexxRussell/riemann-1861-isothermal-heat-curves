module

public import Heat.Flows.UnitNormalTransfer
public import Heat.Flows.SurfaceConverse
public import Heat.Flows.LocalMotionCylinder
public import Heat.Flows.LocalMotionRealizes
public import Heat.Flows.LocalMotionSpace

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

open Focal

namespace Spatial
open Heat.Helmholtz Transnormal
open scoped ContDiff

variable {B U : Set Point} {r s f : Scalar} {x y : Point}
    {A : Labels → Point} {W V : Labels → Labels}

variable {I : Set ℝ} {u : ℝ → Scalar}

variable {a : Support} {F : ℝ → ℝ}

namespace Form
variable (f₀ : Form B r a F)
include f₀

open Quadratic FiniteHeat Transnormal.RadialModes

variable {p o d : Point} {ρ : ℝ} {E : Point → Point → Prop}

lemma fits (he : Six.Pencil.Fits B r s E) : Six.Pencil.Fits B (a.dist 0) s E := by
  constructor
  · intro x hx y hy he'
    apply he.lower _ hx _ hy
    change y ∈ arc r s B x
    rw [f₀.arcs s Subset.rfl hx]
    exact he'
  intro x hx y hy he'
  obtain ⟨ha,hb⟩ := pair_eq_iff.mp (he.upper _ hx _ hy he')
  exact pair_eq_iff.mpr ⟨(f₀.level hx hy).mp ha,hb⟩

theorem realizes (h : Snapshot.Chart B r s) (hu : Realizes B (a.dist 0) s u) :
    Realizes B r s u := by
  intro I hi ht
  obtain ⟨hv,hf⟩ := hu I hi ht
  have hh (t) (ht : t ∈ I) : basicOnFibres r s B (u t) := by
    intro x hx y hy he
    obtain ⟨ha,hb⟩ := pair_eq_iff.mp he
    exact hf t ht x hx y hy (pair_eq_iff.mpr ⟨(f₀.level hx hy).mp ha,hb⟩)
  exact ⟨⟨h,hv.conn,hi,hv.heat,fun t hr => on_components (hh t hr),hv.spans⟩,hh⟩

end Form
end Spatial

end Moving
end Heat.Flows
