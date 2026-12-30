module

public import Heat.Helmholtz.GramChoice

@[expose] public section

/-! The exact reduction of the Helmholtz equation to a pair of
second-order linear equations on the label plane. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


variable {a b c : Scalar} {x : Point} {C D : Labels → Point} {W : Labels → Labels}
    {F : Labels → ℝ} {μ : ℝ}

lemma Submersion.pair_cont (h : Submersion a b x) : ContinuousAt (pair a b) x :=
  pair_continuous h.aa.continuousAt h.ab.continuousAt

lemma Submersion.pair_ana (h : Submersion a b x) : AnalyticAt ℝ (pair a b) x := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact h.aa.contDiffAt
  · exact h.ab.contDiffAt

lemma Submersion.separate (h : Submersion a b x) {t : Scalar} (ht : AnalyticAt ℝ t x)
    (hn : Z a b t x ≠ 0) {U V : ℝ}
    (he : ∀ᶠ y in 𝓝 x, pair a b y = pair a b x → U + t y * V = 0) :
    V = 0 ∧ U = 0 := by
  have hh : V = 0 := by
    by_contra hv
    obtain ⟨B,hB,ho,hx⟩ := mem_nhds_iff.mp he
    apply hn
    apply Z_of_arc_constant ho hx h.aa h.ab ht
    intro y hy
    have h₀ := hB (on_arc hy).1 (pair_eq_iff.mpr (on_arc hy).2)
    have h₁ := hB hx rfl
    exact mul_right_cancel₀ hv (add_left_cancel (h₀.trans h₁.symm))
  exact ⟨hh,by simpa [hh] using he.self_of_nhds rfl⟩

lemma NormalizedLine.near (h : NormalizedLine a b x C D) :
    ∀ᶠ y in 𝓝 x, NormalizedLine a b y C D := by
  have ha := h.submersion
  have hp : ContinuousAt (fun z => resultant (C z) (D z)) (pair a b x) := by
    have hc := continuousAt_pi.mp h.intercept.continuousAt
    have hd := continuousAt_pi.mp h.direction.continuousAt
    exact ((hc 0 |>.pow 2).sub (((continuousAt_const.mul (hc 0)).mul (hc 1)).mul (hd 1))).add
      ((continuousAt_const.mul ((hc 1).pow 2)).mul (hd 0))
  have hn : AnalyticAt ℝ (Z a b (parameter a b)) x :=
    anaZ ha.aa ha.ab (anaCoord ha.aG 2)
  filter_upwards [ha.near,ha.pair_cont.eventually h.intercept.eventually_analyticAt,
    ha.pair_cont.eventually h.direction.eventually_analyticAt,
    ha.pair_cont.eventually (hp.eventually (lt_mem_nhds h.positive)),
    hn.continuousAt.eventually_ne h.rate,
    ha.pair_cont.eventually (eventually_eventually_nhds.mpr h.normalized),
    eventually_eventually_nhds.mpr h.formula] with y a b c d e f g
  exact ⟨a,b,c,d,e,f,g⟩

def FlowEquation (C D : Labels → Point) (W : Labels → Labels)
    (F : Labels → ℝ) (μ : ℝ) (q : Labels) : Prop :=
  normal F q ⬝ᵥ D q = 0 ∧ normal F q ⬝ᵥ C q + fderiv ℝ F q (W q) = μ * F q

structure Ordinary (a b : Scalar) (x : Point) (C D : Labels → Point)
    (W : Labels → Labels) : Prop extends NormalizedLine a b x C D where
  analytic : AnalyticAt ℝ W (pair a b x)
  drift_eq : ∀ᶠ y in 𝓝 x, drift a b y = W (pair a b y)

namespace Ordinary

lemma near (h : Ordinary a b x C D W) : ∀ᶠ y in 𝓝 x, Ordinary a b y C D W := by
  filter_upwards [h.toNormalizedLine.near,h.submersion.pair_cont.eventually
    h.analytic.eventually_analyticAt,eventually_eventually_nhds.mpr h.drift_eq] with y a b c
  exact ⟨a,b,c⟩

lemma expression (h : Ordinary a b x C D W) (hf : AnalyticAt ℝ F (pair a b x)) :
    let q := pair a b x
    laplacian (F ∘ pair a b) x =
      normal F q ⬝ᵥ C q + fderiv ℝ F q (W q) + parameter a b x * (normal F q ⬝ᵥ D q) := by
  dsimp
  rw [lap_chain h.submersion.aa.contDiffAt h.submersion.ab.contDiffAt hf.contDiffAt,
    h.formula.self_of_nhds,h.drift_eq.self_of_nhds,dotProduct_add,dotProduct_smul,smul_eq_mul]
  ring

lemma equations (h : Ordinary a b x C D W) (hf : AnalyticAt ℝ F (pair a b x))
    (he : ∀ᶠ y in 𝓝 x, laplacian (F ∘ pair a b) y = μ * F (pair a b y)) :
    FlowEquation C D W F μ (pair a b x) := by
  have ht : AnalyticAt ℝ (parameter a b) x := anaCoord h.submersion.aG 2
  unfold FlowEquation
  rw [← sub_eq_zero (b:=μ*F (pair a b x))]
  apply h.submersion.separate ht h.rate
  filter_upwards [h.near,he] with y hy hy' hq
  have hh := hy.expression (F:=F) (hq.symm ▸ hf)
  dsimp at hh
  rw [hh,hq] at hy'
  linear_combination hy'

theorem equivalence (h : Ordinary a b x C D W) (hf : AnalyticAt ℝ F (pair a b x)) :
    (∀ᶠ y in 𝓝 x, laplacian (F ∘ pair a b) y = μ * F (pair a b y)) ↔
    ∀ᶠ q in 𝓝 (pair a b x), FlowEquation C D W F μ q := by
  constructor
  · intro he
    apply h.submersion.recover
    filter_upwards [h.near,h.submersion.pair_cont.eventually hf.eventually_analyticAt,
      eventually_eventually_nhds.mpr he] with y hy hyf hye
    exact hy.equations hyf hye
  intro he
  filter_upwards [h.near,h.submersion.pair_cont.eventually hf.eventually_analyticAt,
    h.submersion.pair_cont.eventually he] with y hy hyf hye
  rw [hy.expression hyf,hye.1,hye.2,mul_zero,add_zero]

end Ordinary

end Heat.Helmholtz.Fiber
