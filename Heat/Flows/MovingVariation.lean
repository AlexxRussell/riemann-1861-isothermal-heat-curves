module

public import Heat.Flows.MovingAnalytic
public import Heat.Flows.TransLocal
public import Heat.Flows.SnapshotSecant

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz Transnormal
open scoped ContDiff

variable {B U : Set Point} {r s f : Scalar} {x y : Point}
    {A : Labels → Point} {W V : Labels → Labels}

namespace Vertical
variable (h : LineChart B r s A vertical W V)
include h

lemma chart : Snapshot.Chart B r s :=
  ⟨h.dom,fun _ hx => (h.first _ hx).contDiffAt,
    fun _ hx => (h.second _ hx).contDiffAt,h.reg⟩

lemma labels (hx : x ∈ B) : AnalyticAt ℝ (pair r s) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact h.first _ hx
  · exact h.second _ hx

lemma line (hx : x ∈ B) :
    gram r s x = A (pair r s x) + (speed s x-A (pair r s x) 2) • Split.last ∧
    drift r s x = W (pair r s x) + (speed s x-A (pair r s x) 2) • V (pair r s x) := by
  obtain ⟨l,h₁,h₂⟩ := h.image _ hx
  have he : speed s x-A (pair r s x) 2 = l := by
    change gram r s x 2 - A (pair r s x) 2 = _
    rw [h₁]
    simp [vertical,Split.last]
  rw [he]
  exact ⟨h₁,h₂⟩

lemma different (hU : U ⊆ B) (ho : IsOpen U) (hx : x ∈ U) :
    ∃ y ∈ arc r s U x, speed s y ≠ speed s x := by
  by_contra! h₀
  have hg (y : Point) (hy : y ∈ arc r s U x) : gram r s y = gram r s x := by
    rw [(line h (hU (on_arc hy).1)).1,(line h (hU hx)).1,pair_eq_iff.mpr (on_arc hy).2,
      h₀ y hy]
  have hr : arcRank r s U x = 1 :=
    rankOn_one (fun y hy z hz => (hg y hy).trans (hg z hz).symm)
  have := h.varies U hU ho x hx
  omega

lemma varies (hx : x ∈ B) : ¬ Fiber.Basic (Heat.Helmholtz.tangent r s) x (speed s) := by
  intro hb
  obtain ⟨U,ho,_,hu,he⟩ := neighborhood_ball
    ((show ∀ᶠ z in 𝓝 x, z ∈ B from h.dom.mem_nhds hx).and hb.flat)
  have hU : U ⊆ B := fun _ hz => (he _ hz).1
  have H : RegularArc r s U x :=
    ⟨ho,hu,h.first.mono hU,h.second.mono hU,fun _ hz => h.reg _ (hU (on_arc hz).1)⟩
  obtain ⟨y,hy,hn⟩ := different h hU ho hu
  exact hn (H.constant (fun _ hz => speed_analytic (h.second _ (hU (on_arc hz).1)))
    (fun _ hz => (he _ (on_arc hz).1).2) y hy)

end Vertical
end Spatial

end Moving
end Heat.Flows
