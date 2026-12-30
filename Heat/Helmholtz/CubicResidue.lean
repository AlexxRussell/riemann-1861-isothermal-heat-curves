module

public import Heat.Helmholtz.CubicEquation

@[expose] public section

/-! If the rows at a fixed point of the complexified motion were
proportional, the reciprocal logarithmic derivative would have a pole
of residue −3. Clearing the row and its derivative excludes the pole. -/

noncomputable section
namespace Heat.Helmholtz.Hol.Cube
open Complex Set Filter Flows Matrix
open scoped ComplexConjugate
open scoped Topology ContDiff


def T (s y : ℂ) := 2*(s-y)*(s+y)*(2*s-y)
def W (s k y : ℂ) := -13*s^2+16*s*y-7*y^2-k*s*(s-y)*(s+y)

lemma T_deriv (s : ℂ) : deriv (T s) (-s) = 12*s^2 := by
  have hd := (((hasDerivAt_const (-s) (2:ℂ)).fun_mul
    ((hasDerivAt_id' (-s)).const_sub s)).fun_mul
    ((hasDerivAt_id' (-s)).const_add s)).fun_mul ((hasDerivAt_id' (-s)).const_sub (2*s))
  unfold T
  rw [hd.deriv]
  ring

lemma W_value (s k : ℂ) : W s k (-s) = -36*s^2 := by unfold W; ring

lemma critical_row (s y h k : ℂ) :
    bb (-(s^2)) y h s - k * aa (-(s^2)) s y =
      s*(s+y)*(W s k y - T s y * h) := by
  unfold bb aa cc dd T W
  ring

lemma critical_ne {s y : ℂ} (hs : s ≠ 0) (hy : y ≠ s) (hy' : y ≠ -s) :
    aa (-(s^2)) s y ≠ 0 := by
  unfold aa
  rw [show s*(s-y)+2*(-s^2) = -s*(s+y) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr hy.symm)
    (pow_ne_zero _ (mul_ne_zero (neg_ne_zero.mpr hs) (by rw [add_comm]; exact fun e => hy' (eq_neg_of_add_eq_zero_left e))))

variable {p q s : ℂ} {u g v h : ℂ → ℂ}

lemma second_residue {f F : ℂ → ℂ} {y : ℂ} (ha : AnalyticAt ℂ h y)
    (hf : AnalyticAt ℂ f y) (_hF : AnalyticAt ℂ F y)
    (hv : v y = deriv h y + h y^2) (he : (fun z => f z * h z) =ᶠ[𝓝 y] F) :
    f y ^ 2 * v y = f y * deriv F y - deriv f y * F y + F y^2 := by
  have hd := (hf.differentiableAt.hasDerivAt.fun_mul ha.differentiableAt.hasDerivAt).deriv
  have hh : f y * h y = F y := he.eq_of_nhds
  rw [hv,← he.deriv_eq,hd,← hh]
  ring

lemma forbidden_residue {c : ℂ} (hs : s ≠ 0) (hp : p ≠ s) (hp' : p ≠ -s)
    (ha : AnalyticAt ℂ h q) (hv : ∀ᶠ y in 𝓝 q, v y = deriv h y + h y ^ 2)
    (hr : ∀ᶠ y in 𝓝 q, eqn (-(s^2)) y p (v y) (h y) (u p) (g p) = 0)
    (he : (fun y => T s y*h y) =ᶠ[𝓝 q] W s c) : False := by
  let a := fun y => aa (-(s^2)) y p
  let b := bb (-(s^2)) p (g p)
  let r := rr (-(s^2)) p (u p) (g p)
  let f := T s
  let F := W s c
  let K := fun y => a y*(f y*deriv F y - deriv f y*F y + F y^2) +
    b y*f y*F y - f y^2*r y
  have hT (y : ℂ) : AnalyticAt ℂ f y := by unfold f T; fun_prop
  have hW (y : ℂ) : AnalyticAt ℂ F y := by unfold F W; fun_prop
  have hK : AnalyticOnNhd ℂ K univ := by
    intro y _
    have ht := (hT y).deriv
    have hw := (hW y).deriv
    unfold K a b r bb rr aa cc dd
    fun_prop
  have hz : K =ᶠ[𝓝 q] 0 := by
    filter_upwards [ha.eventually_analyticAt,hv,hr,eventually_eventually_nhds.mpr he]
      with y hy hv' hr' hy'
    have e := second_residue hy (hT y) (hW y) hv' hy'
    have e' : f y * h y = F y := hy'.self_of_nhds
    have hr'' : a y * v y + b y * h y = r y := to_row hr'
    unfold K
    rw [← e,← e',← hr'']
    simp only [Pi.zero_apply]
    ring
  have hx := hK.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ _) hz (mem_univ (-s))
  have ha' : a (-s) ≠ 0 := by
    simpa only [a,neg_sq,neg_neg] using
      (critical_ne (s:=-s) (neg_ne_zero.mpr hs) hp' (by simpa))
  have hy : a (-s) * (1728*s^4) = 0 := by
    change K (-s) = 0 at hx
    unfold K f F at hx
    rw [T_deriv,W_value,show T s (-s) = 0 by simp [T]] at hx
    linear_combination hx
  exact (mul_ne_zero ha' (by positivity)) hy

end Heat.Helmholtz.Hol.Cube
