module

public import Heat.Helmholtz.RankTwoAtlas
public import Heat.Flows.LowRanks

@[expose] public section

/-! The pair (xy,exp z) on x>0 has a genuine rank-two Gram line.
A continuous positive range of eigenvalues gives new completions. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


namespace Sharp

open Flows.Parallel

def half : Set Point := {x | 0 < x 0}

def product (x : Point) := x 0*x 1
def mode (c k : ℝ) (x : Point) := (1+c*product x)*exp (k*x 2)

def base : Point := ![1,0,0]

lemma base_mem : base ∈ half := show (0:ℝ) < 1 from zero_lt_one

lemma open_half : IsOpen half := isOpen_lt continuous_const (continuous_apply _)

lemma connected_half : IsPreconnected half := by
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb hh
  change 0 < a*x 0+b*y 0
  change 0 < x 0 at hx
  change 0 < y 0 at hy
  rcases ha.eq_or_lt with he|he
  · rw [← he,zero_mul,zero_add]
    exact mul_pos (by linarith) hy
  exact add_pos_of_pos_of_nonneg (mul_pos he hx) (mul_nonneg hb hy.le)

lemma dprod : Partials product (fun x => x 1) (fun x => x 0) (fun _ => 0) := by
  unfold product
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma eig_prod : Eigen product 0 := by
  refine ⟨by unfold product; fun_prop,fun p => ?_⟩
  simp [dprod.lap,coordinate,Function.update]

lemma dmode (c k : ℝ) : Partials (mode c k)
    (fun x => c*x 1*exp (k*x 2)) (fun x => c*x 0*exp (k*x 2))
    (fun x => k*mode c k x) := by
  unfold mode product
  constructor <;> funext p <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma eig_mode (c k : ℝ) : Eigen (mode c k) (k^2) := by
  refine ⟨by unfold mode product; fun_prop,fun p => ?_⟩
  refine ((dmode c k).trace (r:=0) (s:=0) (t:=k^2*mode c k p) ?_ ?_ ?_).trans (by ring)
  all_goals apply coordinate_of_deriv; simp [mode,product,Function.update]; compute_derivative

lemma regular_pair {x : Point} (hx : x ∈ half) : regular product exponential x := by
  intro he
  have hh := congrFun he 0
  rw [dprod.grad,de.grad,cross_apply] at hh
  exact (show x 0 ≠ 0 from (show 0 < x 0 from hx).ne')
    (by simpa [exponential,exp_ne_zero] using hh)

lemma completion {k : ℝ} (hk : k ≠ 0) (h₁ : 1 ≠ k^2) (c : ℝ) :
    Triple half product exponential (mode c k) 0 1 (k^2) := by
  refine ⟨⟨zero_ne_one,(pow_ne_zero _ hk).symm,h₁⟩,eig_prod.onSet _,
    exponential_mode.onSet _,(eig_mode c k).onSet _,fun p hp => ?_⟩
  apply plane_of_regular (regular_pair hp) (r:=c*exp (k*p 2))
    (s:=k*mode c k p / exponential p)
  rw [dprod.grad,de.grad,(dmode c k).grad]
  have ne : exponential p ≠ 0 := exp_ne_zero _
  funext i
  fin_cases i <;> simp [div_mul_cancel₀ _ ne] <;> ring

lemma gram (p : Point) : Flows.gram product exponential p =
    ![(p 0)^2+(p 1)^2,0,(exponential p)^2] := by
  rw [Flows.gram,dprod.grad,de.grad]
  funext i
  fin_cases i <;> simp <;> ring

lemma arc_bound {p : Point} (hp : p ∈ half) : arcRank product exponential half p ≤ 2 := by
  apply rankOn_le_two (mem_arc _ _ hp) (v:=![1,0,0]) (by simp)
  intro y hy
  refine ⟨(y 0)^2+(y 1)^2-((p 0)^2+(p 1)^2),?_⟩
  rw [gram,gram,(on_arc hy).2.2]
  funext i
  fin_cases i <;> simp

lemma nonzero_first : first product exponential base ≠ 0 := by
  have ha := Reg.eigen_analytic open_half (eig_prod.onSet half) base base_mem
  have hb := Reg.eigen_analytic open_half (exponential_mode.onSet half) base base_mem
  have he := hasDerivAt_pi.mp (Z_line product exponential (anaGram ha hb).differentiableAt) 0
  have hd : HasDerivAt (fun t => Flows.gram product exponential
      (traceLine product exponential base t) 0) 2 0 := by
    simp [gram,traceLine,tangent,dprod.grad,de.grad,base,exponential,cross_apply]
    compute_derivative
  have hn : first product exponential base 0 = 2 := he.unique hd
  exact fun hz => (by rw [hz,Pi.zero_apply] at hn; norm_num at hn)

theorem rank : pairRank half product exponential = 2 := by
  have h := completion (k:=2) (by norm_num) (by norm_num) 1
  obtain ⟨p,hp,_,he⟩ := (generic_pair h open_half connected_half
    ⟨base,base_mem,regular_pair base_mem⟩).witness ⟨base,base_mem⟩
  have hu := arc_bound hp
  have hn : pairRank half product exponential ≠ 1 :=
    fun hx => nonzero_first (pair_one_iff.mp hx base base_mem)
  have := pair_bounds half product exponential
  omega

end Sharp

end Heat.Helmholtz.Fiber
