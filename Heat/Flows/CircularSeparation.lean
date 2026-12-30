module

public import Heat.Flows.CircularSlice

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

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

structure SplitDrift (B : Set Point) (b : Scalar) (μ ν η ε : ℝ) : Prop where
  first : ∀ y ∈ B, circle b y = μ*b y + η
  second : ∀ y ∈ B, axial b y = ν*b y + ε

lemma Patch.split (h : Patch B b) (hc : IsPreconnected B) (hl : Circular.levels B b) (hx : x ∈ B) :
    ∃ μ ν η ε, SplitDrift B b μ ν η ε := by
  have hr := h.positive _ hx
  obtain ⟨m,n,he⟩ := (h.at_level hl hx).self_of_nhds
  obtain ⟨δ,hδ,hm⟩ := Metric.mem_nhds_iff.mp (h.at_level hl hx)
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_add_of_pos_right (r x) hδ)
  obtain ⟨p,q,hf⟩ := hm (show s ∈ Metric.ball (r x) δ by
    rw [Metric.mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hs)]
    linarith)
  let A := 1 / r x^2
  let C := 1 / s^2
  have hne : A-C ≠ 0 := by
    exact sub_ne_zero.mpr (ne_of_gt (one_div_lt_one_div_of_lt (by positivity)
      (by nlinarith : r x^2 < s^2)))
  let μ := (m-p)/(A-C)
  let η := (n-q)/(A-C)
  have h₁ : circle b =ᶠ[𝓝 x] fun y => μ*b y + η := by
    filter_upwards [he,hf] with y hy hz
    rw [show circle b y / r x^2 = A*circle b y from (one_div_mul_eq_div _ _).symm] at hy
    rw [show circle b y / s^2 = C*circle b y from (one_div_mul_eq_div _ _).symm] at hz
    unfold μ η
    rw [div_mul_eq_mul_div,← add_div,eq_div_iff hne]
    linear_combination hy - hz
  have h₂ : axial b =ᶠ[𝓝 x] fun y => (m-A*μ)*b y + (n-A*η) := by
    filter_upwards [he,h₁] with y hy hz
    rw [show circle b y / r x^2 = A*circle b y from (one_div_mul_eq_div _ _).symm,hz] at hy
    linear_combination hy
  have ha : AnalyticOnNhd ℝ (circle b) B := fun _ hy => circle_analytic (h.positive _ hy) (h.second _ hy)
  have hb : AnalyticOnNhd ℝ (axial b) B := fun _ hy => axial_analytic (h.second _ hy)
  have hg (u v : ℝ) : AnalyticOnNhd ℝ (fun y => u*b y + v) B :=
    fun _ hy => (analyticAt_const.mul (h.second _ hy)).add analyticAt_const
  exact ⟨μ,m-A*μ,η,n-A*η,ha.eqOn_of_preconnected_of_eventuallyEq (hg _ _) hc hx h₁,
    hb.eqOn_of_preconnected_of_eventuallyEq (hg _ _) hc hx h₂⟩

variable {μ ν η ε : ℝ}

lemma Patch.orthogonal (h : Patch B b) (hs : SplitDrift B b μ ν η ε) :
    Transnormal.Cylinder B r b μ ν η ε := by
  refine ⟨h.dom,h.first,h.second,h.reg,h.unit,h.perpendicular,h.drift,?_,h.varies⟩
  intro y hy
  rw [lap (h.positive _ hy),hs.first _ hy,hs.second _ hy]
  ring

end Circular
end Transnormal
end Heat.Flows
