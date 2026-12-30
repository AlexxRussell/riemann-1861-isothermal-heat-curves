module

public import Heat.Helmholtz.RecoveryPull

@[expose] public section

/-! The chart of a normalized line has the required regular frame and nonzero vertical rate. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

open Fiber (Ordinary NormalizedLine Submersion profileData FlowEquation)

variable {p : Point} {a b c d e f : Scalar} {C D P Q : Labels → Point}
  {W : Labels → Labels} {F G : Labels → ℝ} {μ ν σ : ℝ} {z : Labels}

def chart (h : NormalizedLine a b p C D) : Model p where
  a := Null.atPoint h.submersion.aa
  b := Null.atPoint h.submersion.ab
  C := table h.submersion (Fiber.Pencil.analytic_component h.intercept 0)
  D := table h.submersion (Fiber.Pencil.analytic_component h.intercept 1)
  U := table h.submersion (Fiber.Pencil.analytic_component h.direction 0)
  V := table h.submersion (Fiber.Pencil.analytic_component h.direction 1)

lemma unit {u : germs p} (hu : evaluate p u ≠ 0) : IsUnit u := by
  obtain ⟨v,hv⟩ := Conic.inverse_of_value hu
  exact isUnit_iff_exists_inv.mpr ⟨v,(mul_comm _ _).trans hv⟩

lemma regular (h : NormalizedLine a b p C D) : Regular (chart h).a (chart h).b := by
  apply unit
  simp only [chart,grad_at,cross_pack,dot_pack,evaluate_at]
  exact (dot_pos h.submersion.reg).ne'

lemma chart_rate (h : NormalizedLine a b p C D) :
    IsUnit (walk (chart h).field (chart h).t) := by
  apply unit
  simp only [Model.field,Model.t,chart,speed,grad_at,cross_pack,dot_pack,Umbilic.walk_pack,evaluate_at]
  exact h.rate

lemma chart_frame (h : NormalizedLine a b p C D) :
    Frame (Line.grad (chart h).a) (Line.grad (chart h).b) ((chart h).C 0 0) ((chart h).D 0 0)
      ((chart h).U 0 0) ((chart h).V 0 0) (chart h).t := by
  refine ⟨regular h,?_,?_,rfl,?_⟩
  · simp only [Model.t,chart,speed,grad_at,dot_pack,table_at]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [h.formula] with x hx
    exact congrFun hx 0
  · simp only [Model.t,chart,speed,grad_at,dot_pack,table_at]
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [h.formula] with x hx
    exact congrFun hx 1
  apply unit
  simp only [chart,table_at,map_sub,map_mul,map_add,map_pow,map_ofNat,evaluate_at]
  exact h.positive.ne'

end Heat.Helmholtz.Recovery
