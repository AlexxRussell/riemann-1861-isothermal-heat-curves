module

public import Heat.Flows.UnitNormalSupport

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

namespace Vertical
variable (h : LineChart B r s A vertical W V)
include h

theorem form {o : Point} {l : ℝ} (hb : B = ball o l)
    (H : Snapshot.System B I r s u)
    (ho : ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = 0)
    (hx : x ∈ B) (hm : Depends r (speed r) x) :
    ∃ (a : Support) (F : ℝ → ℝ), Form B r a F := by
  have hn : ∀ y ∈ B, gradient r y ≠ 0 := by
    intro y hy he
    exact h.reg y hy (by rw [he];simp)
  obtain ⟨a,ha,he⟩ := support h.dom H.conn h.first hn hx (sheet h H ho hx hm)
  have hp : o ∈ B := by
    rw [hb] at hx ⊢
    exact mem_ball (in_ball.mp hx).1
  have ht : MapsTo (a.retract 0 o) B B := by
    intro y hy
    rw [hb] at hy ⊢
    exact Support.retract_in_ball ha.valid 0 (ha.regular o hp) hy
  let F := r ∘ a.sectionAt 0 o
  have hf : AnalyticOnNhd ℝ F (a.dist 0 '' B) := DistanceLabel.smooth_section ht h.first
  have hr : EqOn r (F ∘ a.dist 0) B := ha.global_descent h.dom H.conn hp ht h.first he
  have hd : ∀ t ∈ a.dist 0 '' B, deriv F t ≠ 0 := by
    rintro _ ⟨y,hy,rfl⟩ hz
    apply hn y hy
    rw [grad_congr (hr.eventuallyEq_of_mem (h.dom.mem_nhds hy)),
      Weighted.grad_scalar (ha.ana hy).differentiableAt
        (hf _ (mem_image_of_mem _ hy)).differentiableAt,hz,zero_smul]
  have hc := H.conn.image (a.dist 0) (show ContinuousOn (a.dist 0) B from
    fun _ hy => (ha.ana hy).continuousAt.continuousWithinAt)
  exact ⟨a,F,ha,hf,hr,hd,injective hc hf hd⟩

end Vertical
end Spatial

end Moving
end Heat.Flows
