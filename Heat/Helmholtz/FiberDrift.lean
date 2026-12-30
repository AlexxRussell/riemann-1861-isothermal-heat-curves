module

public import Heat.Helmholtz.FiberModel

@[expose] public section

/-! A nonzero drift would force a nonzero degree-four coefficient
in the horizontal curvature equation. Vertical transport excludes it. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


namespace Model.Valid

variable {m : Model} {x : Point}

lemma vanishing_top (h : m.Valid x) {a b : ℝ}
    (ha : Grade m.N x 2 m.A a) (hb : Grade m.N x 2 m.B b) : a = 0 ∧ b = 0 := by
  have hx : Grade m.N x 3 (adv m.X m.s) (2*a) :=
    (((h.hx.grade.mul ha).scale 2).adjust (by ring)).congr h.Xs.symm
  have hy : Grade m.N x 3 (adv m.Y m.s) (2*b) :=
    (((h.hy.grade.mul hb).scale 2).adjust (by ring)).congr h.Ys.symm
  have hl : Grade m.N x 4 m.gauss (-4*(a^2+b^2)) := by
    have e := (h.hx.basic h.bH).grade.pad (show 0 < 4 by decide)
    have f := h.bH.grade.mul ((h.bH.grade.pad (show 0 < 2 by decide)).sub ha)
    exact (((e.sub (h.hx.raised hx ha)).sub (h.hy.raised hy hb)).sub
      (f.pad (show 0+2 < 4 by decide))).adjust (by norm_num; ring)
  have hr : Grade m.N x 4 m.twist 0 :=
    (((h.hx.raised hx hb).sub (h.hy.raised hy ha)).sub
      ((h.bH.grade.mul hb).pad (show 0+2 < 4 by decide))).adjust (by norm_num; ring)
  have hp : Grade m.N x 4 m.radial 0 := by
    have e := (h.gp.mul ha).raise
    have f := (h.gq.mul hb).raise
    exact (((e.sub f).sub ((h.gp.mul h.gp).pad (show 1+1 < 4 by decide))).sub
      (h.hx.raised hx h.gp).raise).adjust (by ring)
  have hh := Elimination.leading_zero h.hx.grade hl hp hr h.anU h.square h.transport
  constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]

lemma regular_case (h : m.Valid x) (hd : m.divisor x ≠ 0) :
    m.P x ^2-m.Q x ^2 = 0 ∧ 2*m.P x*m.Q x = 0 := by
  have hi : Basic m.N x ((fun _ => (1:ℝ))/m.divisor) :=
    (Basic.const m.N x 1).div ((Basic.const m.N x 2).mul
      ((h.bH.mul h.bH).add (h.bK.mul h.bK))) hd
  have e := ((h.bH.grade.mul h.row_real).add (h.bK.grade.mul h.row_imag)).mul_base hi.grade
  have f := ((h.bH.grade.mul h.row_imag).sub (h.bK.grade.mul h.row_real)).mul_base hi.grade
  have hd' : ∀ᶠ y in 𝓝 x, m.divisor y ≠ 0 :=
    ((Basic.const m.N x 2).mul ((h.bH.mul h.bH).add (h.bK.mul h.bK))).ana.continuousAt.eventually_ne hd
  have e' : ∃ a, Grade m.N x 2 m.A a := by
    refine ⟨_,e.congr ?_⟩
    filter_upwards [h.row₁,h.row₂,hd'] with y hy hy' hn
    simp only [Pi.mul_apply,Pi.add_apply,Pi.div_apply,hy,hy']
    field_simp
    simp only [divisor,Pi.mul_apply,Pi.add_apply]
    ring
  have f' : ∃ b, Grade m.N x 2 m.B b := by
    refine ⟨_,f.congr ?_⟩
    filter_upwards [h.row₁,h.row₂,hd'] with y hy hy' hn
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.div_apply,hy,hy']
    field_simp
    simp only [divisor,Pi.mul_apply,Pi.add_apply]
    ring
  obtain ⟨a,ha⟩ := e'
  obtain ⟨b,hb⟩ := f'
  obtain ⟨rfl,rfl⟩ := h.vanishing_top ha hb
  have h₁ : Grade m.N x 2 m.realRow 0 := by
    refine ((((h.bH.grade.mul ha).sub (h.bK.grade.mul hb)).scale 2).adjust
      (by ring)).congr ?_
    filter_upwards [h.row₁] with y hy
    simp only [Pi.mul_apply,Pi.sub_apply,hy]
    ring
  have h₂ : Grade m.N x 2 m.imagRow 0 := by
    refine ((((h.bK.grade.mul ha).add (h.bH.grade.mul hb)).scale 2).adjust
      (by ring)).congr ?_
    filter_upwards [h.row₂] with y hy
    simp only [Pi.mul_apply,Pi.add_apply,hy]
    ring
  exact ⟨h.row_real.unique h₁,h.row_imag.unique h₂⟩

lemma combine {p q : ℝ} (e : p^2-q^2=0 ∧ 2*p*q=0) : p^2+q^2=0 := by
  have h : (p^2+q^2)^2 = 0 := by
    rw [show (p^2+q^2)^2 = (p^2-q^2)^2+(2*p*q)^2 by ring,e.1,e.2]
    norm_num
  exact eq_zero_of_pow_eq_zero h

lemma squares_zero {a b : ℝ} (h : a^2+b^2 = 0) : a = 0 ∧ b = 0 := by
  constructor <;> nlinarith [sq_nonneg a,sq_nonneg b]

theorem drift_zero (h : m.Valid x) : m.P x = 0 ∧ m.Q x = 0 := by
  suffices m.P x ^ 2 + m.Q x ^ 2 = 0 by
    exact (squares_zero this)
  by_contra hn
  have hl : ∀ᶠ y in 𝓝 x, m.P y^2+m.Q y^2 ≠ 0 :=
    ((h.bP.ana.continuousAt.pow 2).add (h.bQ.ana.continuousAt.pow 2)).eventually_ne hn
  have hv : ∀ᶠ y in 𝓝 x, m.H y = 0 ∧ m.K y = 0 := by
    filter_upwards [h.near,hl] with y hy hy'
    have hz : m.divisor y = 0 := by
      by_contra he
      exact hy' (combine (hy.regular_case he))
    apply squares_zero
    simp only [divisor,Pi.mul_apply,Pi.add_apply] at hz
    linear_combination hz/2
  apply hn
  apply combine
  constructor
  · apply h.row_real.vanish
    filter_upwards [h.row₁,hv] with y hy hy'
    simp [hy,hy'.1,hy'.2]
  apply h.row_imag.vanish
  filter_upwards [h.row₂,hv] with y hy hy'
  simp [hy,hy'.1,hy'.2]

end Model.Valid

end Heat.Helmholtz.Fiber
