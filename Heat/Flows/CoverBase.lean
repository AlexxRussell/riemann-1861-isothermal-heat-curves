module

public import Heat.Flows.Separation
public import Heat.Flows.Submersion
public import Heat.Flows.Rigidity

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! The regular harmonic pair on the covering space in the first
global obstruction. The only variable Gram entry is exp(2x). -/
namespace Cover

abbrev p := Separation.a
def z (x : Point) := x 2

def center : Point := ![0,0,π]
def domain := ball center 5

lemma dz : Partials z (fun _ => 0) (fun _ => 0) (fun _ => 1) := by
  unfold z
  constructor <;> funext x <;> apply coordinate_of_deriv <;>
    simp [Function.update] <;> compute_derivative

lemma harmonic_z : Eigen z 0 := by
  refine ⟨by unfold z; fun_prop,fun x => ?_⟩
  rw [dz.lap]
  simp [coordinate]

lemma cover_gram (x : Point) : gram p z x = ![exp (x 0)^2,0,1] := by
  rw [gram,Separation.da.grad,dz.grad,dot₃,dot₃,dot₃]
  simp only [Matrix.cons_val,Separation.a]
  congr 1
  · linear_combination exp (x 0)^2 * sin_sq_add_cos_sq (x 1)
  · simp

theorem base_regular (x : Point) : regular p z x := by
  intro he
  have h₀ : -exp (x 0) * sin (x 1) = 0 := by
    have hh := congrFun he 0
    simpa only [Separation.da.grad,dz.grad,cross_apply,Matrix.cons_val,
      mul_one,zero_mul,sub_zero,Pi.zero_apply] using hh
  have h₁ : -(exp (x 0) * cos (x 1)) = 0 := by
    have hh := congrFun he 1
    simpa only [Separation.da.grad,dz.grad,cross_apply,Matrix.cons_val,Separation.a,
      mul_one,zero_mul,zero_sub,Pi.zero_apply] using hh
  have hs := (mul_eq_zero.mp h₀).resolve_left (neg_ne_zero.mpr (exp_pos _).ne')
  have hc := (mul_eq_zero.mp (neg_eq_zero.mp h₁)).resolve_left (exp_pos _).ne'
  have := sin_sq_add_cos_sq (x 1)
  rw [hs,hc] at this
  norm_num at this

lemma cos_no_interval {c t : ℝ} (h : ∀ᶠ x in 𝓝 t, cos x = c) : False := by
  have he : ∀ᶠ x in 𝓝 t, -sin x = 0 := by
    filter_upwards [eventually_eventually_nhds.mpr h] with x hx
    exact (hasDerivAt_cos x).unique ((hasDerivAt_const x c).congr_of_eventuallyEq hx)
  have hh : -cos t = 0 :=
    (hasDerivAt_sin t).neg.unique ((hasDerivAt_const t 0).congr_of_eventuallyEq he)
  have hs := neg_eq_zero.mp he.self_of_nhds
  have hc := neg_eq_zero.mp hh
  have := sin_sq_add_cos_sq t
  rw [hs,hc] at this
  norm_num at this

lemma constant_of_cos {s : Set Point} {f : Scalar} {x y : Point} {c : ℝ}
    (hc : IsPreconnected s) (hf : Continuous f) (he : ∀ w ∈ s, cos (f w) = c)
    (hx : x ∈ s) (hy : y ∈ s) : f x = f y := by
  have h (u) (hu : u ∈ s) (v) (hv : v ∈ s) : ¬ f u < f v := by
    intro huv
    obtain ⟨t,hl,hr⟩ := exists_between huv
    apply cos_no_interval (c := c) (t := t)
    filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Ioo (f u) (f v) from ⟨hl,hr⟩)] with z hz
    obtain ⟨w,hw,rfl⟩ := hc.intermediate_value hu hv hf.continuousOn (Ioo_subset_Icc_self hz)
    exact he w hw
  exact le_antisymm (not_lt.mp (h _ hy _ hx)) (not_lt.mp (h _ hx _ hy))


lemma base_ranks {B : Set Point} (ho : IsOpen B) {x : Point} (hx : x ∈ B) :
    arcRank p z B x = 2 ∧ globalRank p z B x = 2 := by
  apply rank_two_by_rigidity ho hx Separation.mode_a.1.contDiffAt harmonic_z.1.contDiffAt
    (base_regular x) (d := ![1,0,0])
  · intro he
    norm_num at he
  · intro y _
    refine ⟨exp (y 0)^2 - exp (x 0)^2,?_⟩
    rw [cover_gram,cover_gram]
    funext i
    fin_cases i <;> simp
  intro s hs hc hm hg w hw
  have he (y) (hy : y ∈ s) : y 0 = x 0 := by
    have h : exp (y 0)^2 = exp (x 0)^2 := by
      simpa only [cover_gram,Matrix.cons_val] using congrFun (hg y hy) 0
    apply exp_injective
    exact (sq_eq_sq₀ (exp_pos _).le (exp_pos _).le).mp h
  have hf (y) (hy : y ∈ s) : cos (y 1) = cos (x 1) := by
    have h := (hs hy).2.1
    change exp (y 0) * cos (y 1) = exp (x 0)*cos (x 1) at h
    rw [he _ hy] at h
    exact mul_left_cancel₀ (exp_pos _).ne' h
  funext i
  fin_cases i
  · exact he _ hw
  · exact constant_of_cos hc (continuous_apply 1) hf hw hm
  · exact (hs hw).2.2

end Cover
end Heat.Flows
