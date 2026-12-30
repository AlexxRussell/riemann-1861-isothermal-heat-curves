module

public import Heat.Flows.LocalMotionSystem
public import Heat.Flows.SurfaceFrame

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Quadratic.Motion
open Heat.Helmholtz
open scoped ContDiff

variable (R : Motion) {B U : Set Point} {f g : Scalar} {x : Point}
    {I : Set ℝ} {u : ℝ → Scalar}

open Transnormal

lemma preimage_back (U : Set Point) : R.act ⁻¹' (R.rev.act ⁻¹' U) = U := by
  ext x
  simp only [mem_preimage,R.rev_act]

lemma back_subset (hU : U ⊆ R.act ⁻¹' B) : R.rev.act ⁻¹' U ⊆ B := by
  intro y hy
  simpa only [mem_preimage,R.act_rev] using hU hy

theorem frame {w : ℝ → ℝ} (h : Transnormal.Surface.Frame B f g w) :
    Transnormal.Surface.Frame (R.act ⁻¹' B) (f ∘ R.act) (g ∘ R.act) w := by
  have hc : Snapshot.Chart B f g := ⟨h.dom,fun _ hx => (h.first _ hx).contDiffAt,
    fun _ hx => (h.second _ hx).contDiffAt,h.reg⟩
  refine ⟨h.dom.preimage R.cont,fun x hx => (h.first _ hx).comp (R.analytic x),
    fun x hx => (h.second _ hx).comp (R.analytic x),(R.chart hc).reg,?_,?_,?_,?_,?_⟩
  · intro x hx
    rw [R.grad_at (h.first _ hx).differentiableAt,R.scalar,h.unit _ hx]
  · intro x hx
    rw [R.grad_at (h.first _ hx).differentiableAt,R.grad_at (h.second _ hx).differentiableAt,
      R.scalar,h.perpendicular _ hx]
  · intro x hx
    rw [R.lap_at (h.first _ hx),h.drift _ hx]
    rfl
  · rintro _ ⟨x,hx,rfl⟩
    exact h.analytic _ (mem_image_of_mem _ hx)
  intro U hU hO x hx
  have ho := hO.preimage R.rev.cont
  have hy : R.act x ∈ R.rev.act ⁻¹' U := by rwa [mem_preimage,R.rev_act]
  have he := R.arc_rank (hc.restrict ho (R.back_subset hU)) hy
  rw [R.preimage_back] at he
  exact he.trans (h.varies _ (R.back_subset hU) ho _ hy)

end Quadratic.Motion
end Heat.Flows
