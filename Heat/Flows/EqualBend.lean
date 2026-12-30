module

public import Heat.Flows.EqualProjection

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace EqualMetric
open Snapshot Heat.Helmholtz Heat.Helmholtz.Fiber Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b f g F G : Scalar} {x y d w : Point}


def bend (d w : Point) : Scalar := fun x => driftVector d w x ⬝ᵥ driftVector d w x

lemma analytic_speed (d w x : Point) : AnalyticAt ℝ (speed d w) x :=
  anaDot (anaMotion d w x) (anaMotion d w x)

lemma analytic_bend (k : Axis B a b d w) (hx : x ∈ B) : AnalyticAt ℝ (bend d w) x := by
  have ha : AnalyticAt ℝ (driftVector d w) x :=
    ((analytic_speed d w x).inv (speed_positive k hx).ne').smul
      (anaCross (anaMotion d w x) (show AnalyticAt ℝ (fun _ : Point => w) x from analyticAt_const))
  exact anaDot ha ha

lemma bend_on (h : Data B a b) (k : Axis B a b d w) :
    spatial B (fibres a b) (bend d w) := by
  refine ⟨fun _ hx => analytic_bend k hx,?_⟩
  intro x hx y hy he
  obtain ⟨F,G,hF,hG,hr⟩ := h.labels x hx
  have hr' := regular_across h hF.spatial hG.spatial hx hy he hr
  obtain ⟨hs,hu,hv⟩ := parameters (sameGram h hF.spatial hG.spatial hx hy he)
  unfold bend
  rw [expand k hF.spatial hG.spatial hx hr,expand k hF.spatial hG.spatial hy hr',hs,hu,hv,
    drift_dot,drift_dot,drift_dot,drift_dot,radial_descends h k hF _ hx _ hy he,
    radial_descends h k hG _ hx _ hy he]

lemma advected (h : Data B a b) (k : Axis B a b d w) (hf : spatial B (fibres a b) f) :
    descends B (fibres a b) (radial d w f) := by
  intro x hx y hy he
  obtain ⟨F,G,hF,hG,hr⟩ := h.labels x hx
  have hr' := regular_across h hF.spatial hG.spatial hx hy he hr
  obtain ⟨hs,hu,hv⟩ := parameters (sameGram h hF.spatial hG.spatial hx hy he)
  rw [←drift_dot,←drift_dot,expand k hF.spatial hG.spatial hx hr,
    expand k hF.spatial hG.spatial hy hr',hs,hu,hv,radial_descends h k hF _ hx _ hy he,
    radial_descends h k hG _ hx _ hy he]
  have h₁ := (closed h hf hF.spatial).2 _ hx _ hy he
  have h₂ := (closed h hf hG.spatial).2 _ hx _ hy he
  unfold gamma at h₁ h₂
  rw [h₁,h₂]

end EqualMetric
end Heat.Flows
