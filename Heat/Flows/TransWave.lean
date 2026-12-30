module

public import Heat.Flows.TransInfinite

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


variable {κ : ℝ} {g : ℝ → ℝ}

/-- A radial fourth-degree caloric polynomial. Its spatial derivative
separates any two times at strictly positive radius. -/
def wave (κ t s : ℝ) :=
  s^4 + 4*(3+κ)*t*s^2 + 4*(3+κ)*(1+κ)*t^2

lemma wave_good (κ : ℝ) : Good J I (wave κ) := by
  constructor
  · intro t _ s _
    apply ContDiffAt.analyticAt
    unfold wave
    fun_prop
  intro t _ s _
  unfold Function.uncurry wave
  fun_prop

lemma wave_space (κ t s : ℝ) : deriv (wave κ t) s = 4*s^3 + 8*(3+κ)*t*s := by
  have h := ((((hasDerivAt_id' s).fun_pow 4).add
    (((hasDerivAt_id' s).fun_pow 2).const_mul (4*(3+κ)*t))).add_const
      (4*(3+κ)*(1+κ)*t^2)).deriv
  refine h.trans ?_
  norm_num
  ring

lemma wave_second (κ t s : ℝ) :
    deriv (deriv (wave κ t)) s = 12*s^2 + 8*(3+κ)*t := by
  rw [funext (wave_space κ t)]
  refine ((((hasDerivAt_id' s).fun_pow 3).const_mul 4).add
    ((hasDerivAt_id' s).const_mul (8*(3+κ)*t))).deriv.trans ?_
  norm_num
  ring

lemma wave_time (κ t s : ℝ) : time (wave κ) t s = 4*(3+κ)*s^2 + 8*(3+κ)*(1+κ)*t := by
  refine ((((hasDerivAt_id' t).const_mul (4*(3+κ))).mul_const (s^2) |>.const_add (s^4)).add
    (((hasDerivAt_id' t).fun_pow 2).const_mul (4*(3+κ)*(1+κ)))).deriv.trans ?_
  norm_num
  ring

lemma wave_equation (hg : s * g s = κ) (t : ℝ) :
    time (wave κ) t s = radial g (wave κ t) s := by
  rw [radial,wave_space,wave_second,wave_time]
  linear_combination -(4*s^2 + 8*(3+κ)*t) * hg

lemma two_times (hi : IsOpen I) (ht : I.Nonempty) : ∃ u ∈ I, ∃ v ∈ I, u ≠ v := by
  obtain ⟨u,hu⟩ := ht
  obtain ⟨a,b,hu',hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hi.mem_nhds hu)
  obtain ⟨v,hv,hv'⟩ := exists_between hu'.2
  exact ⟨u,hu,v,hab ⟨hu'.1.trans hv,hv'⟩,hv.ne⟩

lemma wave_separates (hk : 0 ≤ κ) (hs : s ≠ 0) {v : ℝ} (hne : t ≠ v) :
    deriv (wave κ t) s ≠ deriv (wave κ v) s := by
  rw [wave_space,wave_space,ne_eq,add_right_inj,mul_left_inj' hs,mul_right_inj' (by positivity)]
  exact hne

end Transnormal
end Heat.Flows
