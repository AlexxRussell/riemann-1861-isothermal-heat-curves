module

public import Heat.Helmholtz.EnvelopeParallel
public import Heat.Helmholtz.ThreeModes
public import Heat.Flows.SnapshotHessian

@[expose] public section

/-! The Hessians of the entire spatial space share a common slope on a
regular singular patch. A failure of the Burgers equation forces global
affinity for every member, including every time slice. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Envelope

variable {p : Labels} {x : Point} {T F : Labels → ℝ}

open Bivariate Snapshot

variable {B : Set Point} {I : Set ℝ} {a b w f g : Scalar} {u : ℝ → Scalar} {t s : ℝ}
    {N : Labels → Point} {A : Labels → ℝ}


structure Sheet (f g : Scalar) (x : Point) (N : Labels → Point) (A : Labels → ℝ) : Prop where
  plane : NormalizedPlane f g 0 x N A
  chart : Singular.Chart N A (pair f g x)

def IsAffine (B : Set Point) (a b f g : Scalar) : Prop :=
  ∀ w, Space B a b w → AffineSpace B f g w

lemma access (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hr : pairRank B (u t) (u s) = 3)
    (hz : ∀ y ∈ B, obstruction (u t) (u s) y = 0)
    (hx : x ∈ B) (hw : wedge (u t) (u s) x 0 ≠ 0) :
    ∃ N A, Sheet (u t) (u s) x N A := by
  have hn : wedge (u t) (u s) x ≠ 0 := fun he => hw (congrFun he 0)
  have hp : RegularPlane (u t) (u s) 0 x :=
    ⟨⟨h.analytic t ht x hx,h.analytic s hs x hx,first_regular (wedge_first hn)⟩,hw,
      (h.dom.eventually_mem hx).mono (rank_three_data hr).1⟩
  obtain ⟨N,A,he⟩ := hp.normal
  exact ⟨N,A,he,Singular.normalized_chart he ((h.dom.eventually_mem hx).mono hz)⟩

namespace Sheet

lemma near (h : Sheet f g x N A) : ∀ᶠ y in 𝓝 x, Sheet f g y N A := by
  filter_upwards [h.plane.near,h.plane.toSubmersion.pair_cont.eventually
    h.chart.near] with y hy hy'
  exact ⟨hy,hy'⟩

lemma axis (e : Sheet (u t) (u s) x N A) (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hx : x ∈ B) (hw : Space B a b w) (hf : AnalyticAt ℝ F (pair (u t) (u s) x))
    (he : w =ᶠ[𝓝 x] F ∘ pair (u t) (u s)) :
    normal F (pair (u t) (u s) x) = normal F (pair (u t) (u s) x) 0 • N (pair (u t) (u s) x) := by
  obtain ⟨d,hd⟩ := h.hessian_axis ht hs hx e.plane.toRegularPlane.nonzero hw hf he
  rw [hd,e.plane.direction_eq,Pi.smul_apply,smul_eq_mul,smul_smul,mul_assoc,
    mul_inv_cancel₀ e.plane.pivot,mul_one]

lemma profile (e : Sheet (u t) (u s) x N A) (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hx : x ∈ B) (hw : Space B a b w) :
    ∃ F, ∃ hf : AnalyticAt ℝ F (pair (u t) (u s) x),
      w =ᶠ[𝓝 x] F ∘ pair (u t) (u s) ∧
      Ruled (Bivariate.atPoint e.chart.tilt) (Bivariate.atPoint hf) := by
  obtain ⟨F,hf,he⟩ := h.profile ht hs hx e.plane.reg hw
  refine ⟨F,hf,he,e.chart.ruled hf ?_⟩
  apply e.plane.toSubmersion.recover
  filter_upwards [h.dom.mem_nhds hx,e.near,eventually_eventually_nhds.mpr he,
    e.plane.toSubmersion.pair_cont.eventually hf.eventually_analyticAt] with y hy hy' ey fy
  exact hy'.axis h ht hs hy hw fy ey

lemma ruling (e : Sheet (u t) (u s) x N A) (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hx : x ∈ B) (hn : ¬ IsAffine B a b (u t) (u s)) :
    Ruling (Bivariate.atPoint e.chart.tilt) := by
  by_contra he
  apply hn
  intro w hw
  obtain ⟨F,hf,hx',hr⟩ := e.profile h ht hs hx hw
  obtain ⟨r,v,d,hg⟩ := hr.obstruction he
  have hh : ∀ᶠ q in 𝓝 (pair (u t) (u s) x), F q = r*q 0+v*q 1+d :=
    Germ.coe_eq.mp (congrArg Subtype.val hg)
  have ha' : AnalyticOnNhd ℝ (fun y => r*u t y + v*u s y + d) B :=
    fun _ hy => ((analyticAt_const.mul (h.analytic _ ht _ hy)).add
      (analyticAt_const.mul (h.analytic _ hs _ hy))).add analyticAt_const
  have h₀ : w =ᶠ[𝓝 x] fun y => r*u t y + v*u s y + d := hx'.trans
    (e.plane.toSubmersion.pair_cont.eventually hh)
  exact ⟨r,v,d,fun _ hy => hw.1.eqOn_of_preconnected_of_eventuallyEq ha' h.conn hx h₀ hy⟩

end Sheet

end Envelope

end Heat.Helmholtz.Fiber
