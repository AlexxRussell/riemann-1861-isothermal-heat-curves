module

public import Heat.Helmholtz.EnvelopeSnapshot

@[expose] public section

/-! Pointwise envelope alternatives with a single slope field for all
members of the spatial space, including every heat snapshot. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Envelope

variable {p : Labels} {x : Point} {T F : Labels → ℝ}

open Bivariate Snapshot

variable {B : Set Point} {I : Set ℝ} {a b w f g : Scalar} {u : ℝ → Scalar} {t s : ℝ}
    {N : Labels → Point} {A : Labels → ℝ}


def Uniform (B : Set Point) (f g : Scalar) (c : ℝ) : Prop :=
  ∀ y ∈ B, wedge f g y 1 = 2*c*wedge f g y 0

def ParallelAt (B : Set Point) (a b f g : Scalar) (c : ℝ) (x : Point) : Prop :=
  regular f g x ∧ ∀ w, Space B a b w →
    ∃ F : Labels → ℝ, AnalyticAt ℝ F (pair f g x) ∧
      w =ᶠ[𝓝 x] F ∘ pair f g ∧ Parallel c F (pair f g x)

def CurvedAt (B : Set Point) (a b f g : Scalar) (x : Point) : Prop :=
  regular f g x ∧ ∃ T P, ∃ ht : Parameter T (pair f g x),
    Ruling (Bivariate.atPoint ht.ana) ∧ SupportLaw T (pair f g x) P ∧
    (∀ᶠ y in 𝓝 x, wedge f g y 1 = 2*T (pair f g y)*wedge f g y 0) ∧
    ∀ w, Space B a b w → ∃ F, AnalyticAt ℝ F (pair f g x) ∧
      w =ᶠ[𝓝 x] F ∘ pair f g ∧ Curved T P F (pair f g x)

namespace Sheet

lemma ratio (e : Sheet f g x N A) :
    wedge f g x 1 = 2*Singular.tiltOf N (pair f g x)*wedge f g x 0 := by
  have hn := e.plane.pivot
  rw [Singular.tiltOf,e.plane.direction_eq,Pi.smul_apply,smul_eq_mul]
  field_simp

lemma uniform_iff (e : Sheet (u t) (u s) x N A)
    (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I) (hx : x ∈ B) (c : ℝ) :
    Uniform B (u t) (u s) c ↔ Bivariate.atPoint e.chart.tilt = scalar _ c := by
  constructor
  · intro h₀
    apply (eq_iff e.chart.tilt analyticAt_const).mpr
    apply e.plane.toSubmersion.recover
    filter_upwards [h.dom.mem_nhds hx,e.near] with y hy hy'
    have hh := mul_right_cancel₀ hy'.plane.pivot (hy'.ratio.symm.trans (h₀ y hy))
    exact mul_left_cancel₀ two_ne_zero hh
  intro he
  have hh : ∀ᶠ q in 𝓝 (pair (u t) (u s) x), Singular.tiltOf N q = c :=
    Germ.coe_eq.mp (congrArg Subtype.val he)
  let W := wedge (u t) (u s)
  have ha (i : Fin 3) : AnalyticOnNhd ℝ (fun y => W y i) B := fun y hy =>
    anaCoord (anaWedge (h.analytic t ht y hy) (h.analytic s hs y hy)) i
  have ht' : AnalyticOnNhd ℝ (fun y => 2*c * W y 0) B :=
    fun y hy => analyticAt_const.mul (ha 0 y hy)
  have hh' : (fun y => W y 1) =ᶠ[𝓝 x] fun y => 2*c*W y 0 := by
    filter_upwards [e.near,e.plane.toSubmersion.pair_cont.eventually hh] with y hy hq
    exact hy.ratio.trans (by rw [hq])
  exact fun _ hy => (ha 1).eqOn_of_preconnected_of_eventuallyEq ht' h.conn hx hh' hy

lemma straight_branch (e : Sheet (u t) (u s) x N A)
    (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I) (hx : x ∈ B) {c : ℝ}
    (hu : Uniform B (u t) (u s) c) :
    ParallelAt B a b (u t) (u s) c x := by
  refine ⟨e.plane.reg,fun w hw => ?_⟩
  obtain ⟨F,hf,he,hr⟩ := e.profile h ht hs hx hw
  rw [(e.uniform_iff h ht hs hx c).mp hu] at hr
  exact ⟨F,hf,he,(parallel_iff hf c).mp hr⟩

lemma curved_branch (e : Sheet (u t) (u s) x N A)
    (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I) (hx : x ∈ B)
    (hn : ¬ IsAffine B a b (u t) (u s))
    (hr : step e₁ (Singular.tiltOf N) (pair (u t) (u s) x) ≠ 0) :
    CurvedAt B a b (u t) (u s) x := by
  have he := e.ruling h ht hs hx hn
  have hT : Parameter (Singular.tiltOf N) (pair (u t) (u s) x) := ⟨e.chart.tilt,hr⟩
  obtain ⟨P,hP⟩ := support_exists hT he
  refine ⟨e.plane.reg,_,P,hT,he,hP,e.near.mono (fun _ hy => hy.ratio),fun w hw => ?_⟩
  obtain ⟨F,hf,he',hr⟩ := e.profile h ht hs hx hw
  exact ⟨F,hf,he',(curved_iff hT he hP hf).mp hr⟩

lemma moving (e : Sheet (u t) (u s) x N A)
    (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I) (hx : x ∈ B)
    (hn : ¬ IsAffine B a b (u t) (u s)) (hm : ¬ ∃ c, Uniform B (u t) (u s) c) :
    ∃ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, CurvedAt B a b (u t) (u s) z := by
  have hh : ∃ᶠ q in 𝓝 (pair (u t) (u s) x), step e₁ (Singular.tiltOf N) q ≠ 0 := by
    intro hh
    have hz : X (Bivariate.atPoint e.chart.tilt) = 0 :=
      (zero_iff (step_analytic e.chart.tilt e₁)).mpr
        (hh.mono (fun _ he => not_not.mp he))
    have hr := e.ruling h ht hs hx hn
    unfold Ruling at hr
    obtain ⟨c,hc⟩ := Bivariate.constant (Bivariate.atPoint e.chart.tilt)
      hz (by rw [hr,hz,mul_zero])
    exact hm ⟨c,(e.uniform_iff h ht hs hx c).mpr hc⟩
  have hq : ∃ᶠ y in 𝓝 x,
      step e₁ (Singular.tiltOf N) (pair (u t) (u s) y) ≠ 0 :=
    fun he => hh (e.plane.toSubmersion.recover he)
  refine (hq.and_eventually (e.near.and (h.dom.eventually_mem hx))).mono ?_
  rintro y ⟨hy,hy',hy''⟩
  have hr := (step_analytic hy'.chart.tilt e₁).continuousAt.eventually_ne hy
  filter_upwards [hy'.near,h.dom.mem_nhds hy'',hy'.plane.toSubmersion.pair_cont.eventually hr]
    with z hz hz' hz''
  exact hz.curved_branch h ht hs hz' hn hz''

end Sheet

end Envelope

end Heat.Helmholtz.Fiber
