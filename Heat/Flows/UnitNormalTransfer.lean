module

public import Heat.Flows.UnitNormalFibres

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

lemma law : AnalyticOnNhd ℝ (fun t => a.j / t) (a.dist 0 '' B) := by
  cases a with
  | plane d =>
    simp only [Support.j,zero_div]
    exact fun _ _ => analyticAt_const
  | radial o d =>
    rintro _ ⟨y,hy,rfl⟩
    exact analyticAt_const.div analyticAt_id (Support.radial_pos (f₀.regular _ hy) 0).ne'

theorem frame (h : LineChart B r s A vertical W V)
    (ho : ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = 0) :
    Transnormal.Surface.Frame B (a.dist 0) s (fun t => a.j/t) := by
  have hu := fun y (hy : y ∈ B) => Support.unit_grad f₀.valid (f₀.regular y hy) 0
  have hp := fun y (hy : y ∈ B) => f₀.perp h.dom hy (ho y hy)
  have hc : Snapshot.Chart B r s := ⟨h.dom,fun _ hx => (h.first _ hx).contDiffAt,
    fun _ hx => (h.second _ hx).contDiffAt,h.reg⟩
  refine ⟨h.dom,fun _ hx => f₀.ana hx,h.second,(f₀.chart hc).reg,hu,hp,
    fun _ hx => Support.lap f₀.valid (f₀.regular _ hx) 0,f₀.law,?_⟩
  intro U hU hO x hx
  have hm := mem_arc (a.dist 0) s hx
  refine le_antisymm (rankOn_le_two hm (v := ![0,0,1]) (by simp) ?_) ?_
  · intro y hy
    have hb := hU (on_arc hy).1
    refine ⟨speed s y - speed s x,?_⟩
    rw [gram,gram,hu _ hb,hu _ (hU hx),hp _ hb,hp _ (hU hx)]
    funext i
    fin_cases i <;> simp [speed]
  obtain ⟨y,hy,hn⟩ := Vertical.different h hU hO hx
  rw [f₀.arcs s hU hx] at hy
  exact two_le_rankOn hm hy (fun he => hn (congrFun he 2))

end Form
end Spatial

end Moving
end Heat.Flows
