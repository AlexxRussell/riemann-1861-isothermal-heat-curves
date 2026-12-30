module

public import Heat.Helmholtz.ConeOscillator
public import Heat.Weighted.Dynamics

@[expose] public section

/-! Spectral descent on an arbitrary connected open subset of the upper
half-space. No global connectedness of individual levels is required. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Cone

open Weighted

variable {B : Set Point} {x : Point} {f g : ℝ → ℝ} {σ : ℝ}


variable {u : Scalar} {c : ℝ}

lemma small_ball (ho : IsOpen B) (hx : x ∈ B) (hy : x ∈ upper) :
    ∃ R : ℝ, 0 < R ∧ R ≤ x 1 ∧ ball x R ⊆ B := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  let R := min r (x 1)
  have hR : 0 < R := lt_min hr hy
  refine ⟨R,hR,min_le_right _ _,Subset.trans ?_ hh⟩
  intro y hy
  have hd : (y 0-x 0)^2+(y 1-x 1)^2+(y 2-x 2)^2 < R^2 := hy.2
  rw [Metric.mem_ball,dist_pi_lt_iff hr]
  intro i
  rw [Real.dist_eq]
  apply lt_of_lt_of_le _ (min_le_left r (x 1))
  change |y i-x i| < R
  rw [abs_lt]
  fin_cases i <;> norm_num <;> constructor <;>
    nlinarith [sq_nonneg (y 0-x 0),sq_nonneg (y 1-x 1),sq_nonneg (y 2-x 2)]

lemma basic (ho : IsOpen B) (hB : B ⊆ upper) (hu : EigenOn B u σ)
    (hz : ∀ x ∈ B, Helmholtz.Z H (mode exp) u x = 0) :
    BasicSlice B u := by
  have ha := Reg.eigen_analytic ho (eig_H hB)
  have hb := Reg.eigen_analytic ho (exp_mode.eigen hB)
  have hc := Reg.eigen_analytic ho hu
  have he (p : Point) (hp : p ∈ B) : ∀ y ∈ arc H Q B p, u y = u p := by
    have h : RegularArc H (mode exp) B p :=
      ⟨ho,hp,ha,hb,fun _ h => submersion (hB (on_arc h).1)⟩
    have hh := h.constant (f:=u)
      (fun y hy => hc y (on_arc hy).1) (fun y hy => hz y (on_arc hy).1)
    rwa [arc,same (hB hp)] at hh
  refine ⟨fun _ hx => hu.1.contDiffAt (ho.mem_nhds hx),?_,?_⟩
  · intro p hp v hv w hw
    exact (he p hp v hv).trans (he p hp w hw).symm
  intro p hp v hv w hw
  rw [hu.2 v (on_arc hv).1,hu.2 w (on_arc hw).1,he p hp v hv,he p hp w hw]

lemma spectral (ho : IsOpen B) (hn : B.Nonempty) (hB : B ⊆ upper)
    (hu : EigenOn B u σ) (hf : SliceForm B u c f) :
    σ*c = 0 ∧ OnInterval (s '' B) σ f := by
  have hd (x) (hx : x ∈ B) : H x * (2 * deriv (deriv f) (s x)) = σ*(H x*f (s x)+c) :=
    by rw [← hf.lap ho hB hx,hu.2 x hx,hf.2 x hx]
  obtain ⟨x,hx,y,hy,he,hn⟩ := distinct_heights ho hn hB
  have ha := hd x hx
  rw [he] at ha
  have hm : σ*c = 0 := by
    apply (mul_eq_zero.mp (show (H x-H y)*(σ*c) = 0 by
      linear_combination H y * ha - H x * hd y hy)).resolve_left (sub_ne_zero.mpr hn)
  refine ⟨hm,hf.1,?_⟩
  rintro _ ⟨p,hp,rfl⟩
  apply mul_left_cancel₀ (H_pos (hB hp)).ne'
  rw [hd p hp,mul_add,hm,add_zero,mul_left_comm]

theorem complete (ho : IsOpen B) (hc : IsPreconnected B) (hB : B ⊆ upper) (hx : x ∈ B)
    (hf : Initial σ (s x) 2 f) (hg : Initial σ (s x) 3 g)
    (hu : EigenOn B u σ) (hz : ∀ x ∈ B, Helmholtz.Z H (mode exp) u x = 0) :
    ∃ a b c : ℝ, σ*c = 0 ∧ ∀ y ∈ B, u y = a * mode f y + b * mode g y + c := by
  obtain ⟨R,hR,hr,hs⟩ := small_ball ho hx (hB hx)
  have hr' : x ∈ ball x R := mem_ball hR
  have he : EigenOn (ball x R) u σ := ⟨hu.1.mono hs,fun y hy => hu.2 y (hs hy)⟩
  have ht := basic (open_ball _ _) (hs.trans hB) he (fun y hy => hz y (hs hy))
  obtain ⟨c,l,hl⟩ := (slice_classification hR hr).mp ht
  obtain ⟨hc',hu'⟩ := spectral (open_ball _ _) ⟨x,hr'⟩ (hs.trans hB) he hl
  have hI := (preconnected_ball x R).image s
    (show ContinuousOn s (ball x R) from fun _ hy =>
      (smooth_s (hB (hs hy))).continuousAt.continuousWithinAt)
  let a := 3*l (s x)-deriv l (s x)
  let b := deriv l (s x)-2*l (s x)
  refine ⟨a,b,c,hc',?_⟩
  have hF : AnalyticOnNhd ℝ (fun y => a * mode f y + b * mode g y + c) B :=
    fun y hy => ((analyticAt_const.mul (Reg.eigen_analytic ho (hf.1.eigen hB) y hy)).add
      (analyticAt_const.mul (Reg.eigen_analytic ho (hg.1.eigen hB) y hy))).add analyticAt_const
  apply (Reg.eigen_analytic ho hu).eqOn_of_preconnected_of_eventuallyEq hF hc hx
  filter_upwards [(open_ball x R).mem_nhds hr'] with y hy
  rw [hl.2 y hy,basis (s_open (open_ball x R)) hI hf hg hu'
    (mem_image_of_mem s hy) (mem_image_of_mem s hr')]
  unfold mode a b
  ring

end Cone

end Heat.Helmholtz.Fiber
