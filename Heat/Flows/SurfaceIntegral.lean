module

public import Heat.Flows.SplitPrimitive
public import Heat.Helmholtz.SingularPrimitive

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

namespace Surface
variable {g w c d : ℝ → ℝ} {P Q R T : Labels → ℝ} {y : Point}
open Heat.Helmholtz.Fiber.Envelope

lemma integral (ho : IsOpen J) (hc : IsPreconnected J) (hs : s ∈ J)
    (hf : AnalyticOnNhd ℝ c J) : AnalyticOnNhd ℝ (primitive s c) J := by
  have hd (r) (hr : r ∈ J) := primitive_deriv ho hc hs hf.continuousOn hr
  intro t ht
  obtain ⟨F,hF,h⟩ := Singular.Integral.primitive (hf t ht)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp ((show ∀ᶠ r in 𝓝 t, r ∈ J from ho.mem_nhds ht).and h)
  let V := Metric.ball t δ
  have hz : ∀ r ∈ V, HasDerivAt (fun r => primitive s c r - F r) 0 r := by
    intro r hr
    exact ((hd _ (hb hr).1).sub (hb hr).2).congr_deriv (sub_self _)
  have he := constant_on_interval Metric.isOpen_ball (convex_ball _ _).isPreconnected hz
  apply (hF.add (analyticAt_const (v := primitive s c t - F t))).congr
  filter_upwards [Metric.ball_mem_nhds _ hδ] with r hr
  exact (eq_add_of_sub_eq' (he _ hr t (Metric.mem_ball_self hδ))).symm

structure Gauge (J : Set ℝ) (c d : ℝ → ℝ) : Prop where
  analytic : AnalyticOnNhd ℝ d J
  positive : ∀ t ∈ J, 0 < deriv d t
  equation : ∀ t ∈ J, deriv (deriv d) t + c t * deriv d t = 0
  strict : StrictMonoOn d J

lemma gauge (ho : IsOpen J) (hc : IsPreconnected J) (hs : s ∈ J) (hf : AnalyticOnNhd ℝ c J) :
    ∃ d, Gauge J c d := by
  let u := primitive s c
  let m := fun r => exp (-u r)
  have hu : AnalyticOnNhd ℝ u J := integral ho hc hs hf
  have hm : AnalyticOnNhd ℝ m J := fun _ hr => (hu _ hr).neg.rexp'
  let d := primitive s m
  have ha : AnalyticOnNhd ℝ d J := integral ho hc hs hm
  have hd (r) (hr : r ∈ J) : deriv d r = m r :=
    (primitive_deriv ho hc hs hm.continuousOn hr).deriv
  have hp (r) (hr : r ∈ J) : 0 < deriv d r := (hd _ hr).symm ▸ exp_pos _
  refine ⟨d,ha,hp,?_,strictMonoOn_of_deriv_pos hc.convex ha.continuousOn
    (fun _ hr => hp _ (interior_subset hr))⟩
  intro r hr
  have he : deriv d =ᶠ[𝓝 r] m := Set.EqOn.eventuallyEq_of_mem hd (ho.mem_nhds hr)
  have hv : HasDerivAt u (c r) r := primitive_deriv ho hc hs hf.continuousOn hr
  rw [he.deriv_eq,hd _ hr,show deriv m r = _ from hv.neg.exp.deriv]
  simp only [m,Pi.neg_apply]
  ring

end Surface
end Transnormal
end Heat.Flows
