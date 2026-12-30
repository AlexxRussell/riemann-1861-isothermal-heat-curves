module

public import Heat.Flows.FullRank

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Cubic

def A (p : Point) := exp (p 0) * p 1
def T (p : Point) := exp (p 0)^2
def B (p : Point) := T p * (p 0 + p 2 - 2 * p 1 ^ 2)
def C (p : Point) := A p ^ 3 + A p * B p

lemma dA : Partials A A (fun p => exp (p 0)) (fun _ => 0) := by
  unfold A
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma dB : Partials B (fun p => 2 * B p + T p) (fun p => -4 * p 1 * T p) T := by
  unfold B T
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma dC : Partials C (fun p => 3 * C p + A p * T p)
    (fun p => exp (p 0) * (B p - A p ^ 2)) (fun p => A p * T p) := by
  unfold C B A T
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

theorem mode_A : Eigen A 1 := by
  refine ⟨by unfold A; fun_prop, fun x => ?_⟩
  rw [dA.lap,dA.dx]
  simp [coordinate,Function.update]

theorem mode_B : Eigen B 4 := by
  refine ⟨by unfold B T; fun_prop, fun p => ?_⟩
  have h := dB.trace (x := p) (r := 4 * B p + 4 * T p) (s := -4 * T p) (t := 0)
    (by apply coordinate_of_deriv; simp [B,T,Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [T,Function.update]; compute_derivative)
    (by simp [coordinate,T,Function.update])
  rw [h]
  ring

theorem mode_C : Eigen C 9 := by
  refine ⟨by unfold C B A T; fun_prop, fun p => ?_⟩
  have h := dC.trace (x := p) (r := 9 * C p + 6 * A p * T p)
    (s := -6 * A p * T p) (t := 0)
    (by apply coordinate_of_deriv; simp [C,B,A,T,Function.update]; compute_derivative)
    (by apply coordinate_of_deriv; simp [B,A,T,Function.update]; compute_derivative)
    (by simp [coordinate,A,T,Function.update])
  rw [h]
  ring

theorem cross_first (p : Point) :
    (gradient A p ⨯₃ gradient B p) 0 = exp (3 * p 0) := by
  have he := exp_natCast_mul 3 (p 0)
  norm_num at he
  rw [dA.grad,dB.grad,cross_apply,he]
  simp [T]
  ring

theorem submersion (p : Point) : regular A B p := by
  intro h
  have he := cross_first p
  rw [h,Pi.zero_apply] at he
  exact (exp_ne_zero _) he.symm

theorem class_five (D : Set Point) : Triple D A B C 1 4 9 := by
  refine ⟨by norm_num,mode_A.onSet D,mode_B.onSet D,mode_C.onSet D,fun p _ => ?_⟩
  apply plane_of_regular (submersion p) (r := 3 * A p ^ 2 + B p) (s := A p)
  rw [dA.grad,dB.grad,dC.grad]
  funext i
  fin_cases i <;> simp [C,A,T] <;> ring

def parabola (a b t : ℝ) : Point :=
  ![t + a^2, a * (2*b - 3*t), 2*t^2 + (4*b + 16*a^2)*t + 4*b^2]

theorem gram_parabola (p : Point) : gram A B p = parabola (A p) (B p) (T p) := by
  rw [gram,dA.grad,dB.grad,dot₃,dot₃,dot₃]
  funext i
  fin_cases i <;> simp [parabola,A,T] <;> ring


lemma rank_le_three (D : Set Point) {p : Point} (hp : p ∈ D) :
    globalRank A B D p ≤ 3 := by
  apply rankOn_le_three (self_mem_fibre hp A B) (v := ![3 * A p,1,0])
  · intro h
    have hc := congrFun h 1
    simp at hc
  · rintro q ⟨_,ha,hb⟩
    rw [gram_parabola,gram_parabola,ha,hb,dot₃,dot₃]
    simp [parabola]
    ring

def curve (p : Point) (t : ℝ) : Point :=
  ![t, A p / exp t, B p / exp t ^ 2 - t + 2 * (A p / exp t)^2]

theorem curve_self (p : Point) : curve p (p 0) = p := by
  funext i
  fin_cases i <;> simp [curve,A,B,T,exp_ne_zero]
  ring

lemma curve_cont (p : Point) : Continuous (curve p) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [curve] <;> fun_prop (disch := intro x; positivity)

lemma curve_fibre (p : Point) (t : ℝ) :
    A (curve p t) = A p ∧ B (curve p t) = B p := by
  constructor
  · change exp t * (A p / exp t) = _
    exact mul_div_cancel₀ _ (exp_ne_zero _)
  · change exp t ^ 2 * (t + (B p / exp t ^ 2 - t + 2 * (A p / exp t)^2)
      - 2 * (A p / exp t)^2) = _
    field_simp
    ring

theorem parabola_cross (a b r s t : ℝ) :
    ((parabola a b s - parabola a b r) ⨯₃ (parabola a b t - parabola a b r)) 1 =
      -2 * (s-r) * (t-r) * (t-s) := by
  simp [parabola,cross_apply]
  ring

theorem arc_ge_three {D : Set Point} (ho : IsOpen D) {p : Point} (hp : p ∈ D) :
    3 ≤ arcRank A B D p := by
  have hm := curve_in_arc (a := A) (b := B) ho hp (curve_self p)
    (Eventually.of_forall fun _ => (curve_cont p).continuousAt)
    (Eventually.of_forall (curve_fibre p))
  obtain ⟨l,u,hlu,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
  obtain ⟨s,hps,hsu⟩ := exists_between hlu.2
  obtain ⟨t,hst,htu⟩ := exists_between hsu
  apply three_le_rankOn (mem_connectedComponentIn (self_mem_fibre hp A B))
    (h ⟨hlu.1.trans hps,hsu⟩) (h ⟨hlu.1.trans (hps.trans hst),htu⟩)
  intro he
  have hc := congrFun he 1
  rw [gram_parabola,gram_parabola,gram_parabola,
    (curve_fibre p s).1,(curve_fibre p s).2,(curve_fibre p t).1,(curve_fibre p t).2,
    parabola_cross,Pi.zero_apply] at hc
  have hs : T p < T (curve p s) := by
    change exp (p 0) ^ 2 < exp s ^ 2
    exact pow_lt_pow_left₀ (exp_lt_exp.mpr hps) (exp_pos _).le (by decide)
  have ht : T (curve p s) < T (curve p t) := by
    change exp s ^ 2 < exp t ^ 2
    exact pow_lt_pow_left₀ (exp_lt_exp.mpr hst) (exp_pos _).le (by decide)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hs.ne'))
    (sub_ne_zero.mpr (hs.trans ht).ne')) (sub_ne_zero.mpr ht.ne') hc

theorem rank_three {D : Set Point} (ho : IsOpen D) {p : Point} (hp : p ∈ D) :
    arcRank A B D p = 3 ∧ globalRank A B D p = 3 := by
  have h := arcRank_le_globalRank A B D p
  have hl := arc_ge_three ho hp
  have hu := rank_le_three D hp
  exact ⟨le_antisymm (h.trans hu) hl,le_antisymm hu (hl.trans h)⟩

def temperature (t : ℝ) (p : Point) :=
  exp t * A p + exp (4*t) * B p + exp (9*t) * C p

theorem heat : Caloric temperature ∧
    ∀ I : Set ℝ, IsOpen I → I.Nonempty → ∀ p, Spanning temperature I p := by
  have h := three_modes mode_A mode_B mode_C (by norm_num)
  simp only [one_mul] at h
  exact ⟨h.1,fun I ho hi p => (h.2 I ho hi p).mpr ((class_five univ).rank p (mem_univ _))⟩

end Cubic
end Heat.Flows
