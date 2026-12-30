module

public import Heat.Helmholtz.PencilEquation

@[expose] public section

/-! Clearing the two Cramer numerators extends an identity of
holomorphic germs to the origin. The determinant must vanish there even
when the original image domain does not meet the origin. -/

noncomputable section
namespace Heat.Helmholtz.Hol
open Complex Set Filter
open scoped ComplexConjugate
open scoped Topology ContDiff


def scaled (A B x u g d : ℂ) :=
  euler A B x (conj x) ^ 2 * u * conj d + euler A B (conj x) x ^ 2 * conj u * d +
  2*euler A B x (conj x) * euler A B (conj x) x * g * conj g +
  drift A B x (conj x) * g * conj d + drift A B (conj x) x * conj g * d +
  4*(A^2-B^2)*d*conj d

lemma scale_identity (A B x u g d : ℂ) :
    scaled A B x (d*u) (d*g) d = bilinear A B x (conj x) u g (conj u) (conj g) * d * conj d := by
  simp only [scaled,bilinear,map_mul]
  ring

lemma real_conj {u : ℂ → ℂ} {x : ℂ} (hu : AnalyticAt ℝ u x) :
    AnalyticAt ℝ (fun z => conj (u z)) x :=
  (conjCLE.toContinuousLinearMap.analyticAt _).comp hu

variable {A B p : ℂ} {u g d U V : ℂ → ℂ}

lemma scaled_analytic (A B : ℂ)
    (hu : ∀ x, AnalyticAt ℂ U x) (hv : ∀ x, AnalyticAt ℂ V x) (hd : ∀ x, AnalyticAt ℂ d x) :
    AnalyticOnNhd ℝ (fun x => scaled A B x (U x) (V x) (d x)) univ := by
  intro x _
  have hU := (hu x).restrictScalars (𝕜:=ℝ)
  have hV := (hv x).restrictScalars (𝕜:=ℝ)
  have hD := (hd x).restrictScalars (𝕜:=ℝ)
  have hUb := real_conj hU
  have hVb := real_conj hV
  have hDb := real_conj hD
  have hx : AnalyticAt ℝ (fun z : ℂ => conj z) x := real_conj analyticAt_id
  unfold scaled euler drift
  fun_prop

lemma vanishing_factor (hne : A^2 ≠ B^2)
    (he : ∀ᶠ z in 𝓝 p, diagonal A B u g z = 0)
    (hu : ∀ x, AnalyticAt ℂ U x) (hv : ∀ x, AnalyticAt ℂ V x) (hd : ∀ x, AnalyticAt ℂ d x)
    (h1 : ∀ᶠ x in 𝓝 p, U x = d x * u x ∧ V x = d x * g x) :
    d 0 = 0 := by
  have hz : (fun x => scaled A B x (U x) (V x) (d x)) =ᶠ[𝓝 p] 0 := by
    filter_upwards [he,h1] with z h h'
    dsimp
    rw [h'.1,h'.2,scale_identity]
    change diagonal A B u g z * _ * _ = 0
    rw [h,zero_mul,zero_mul]
  have h := (scaled_analytic A B hu hv hd).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ _) hz (mem_univ 0)
  have hh : 4 * (A ^ 2 - B ^ 2) * d 0 * conj (d 0) = 0 := by
    simpa [scaled,euler,drift] using h
  by_contra hd'
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hne))
    hd') (by simpa using hd')) hh

lemma cramer_data {a b c d e f u g : ℂ} (h : a*u + b*g = c) (k : d*u + e*g = f) :
    c*e-b*f = (a*e-b*d)*u ∧ a*f-c*d = (a*e-b*d)*g := by
  rw [← h,← k]
  constructor <;> ring

lemma row_det_zero {y z v h w k : ℂ} (hne : A^2 ≠ B^2)
    (he : ∀ᶠ x in 𝓝 p, diagonal A B u g x = 0)
    (he₁ : ∀ᶠ x in 𝓝 p, bilinear A B x y (u x) (g x) v h = 0)
    (he₂ : ∀ᶠ x in 𝓝 p, bilinear A B x z (u x) (g x) w k = 0) :
    euler A B 0 y ^ 2 * slopeG A B z k 0 - slopeG A B y h 0 * euler A B 0 z ^ 2 = 0 := by
  let a := fun x => euler A B x y ^ 2
  let d := fun x => euler A B x z ^ 2
  let b := slopeG A B y h
  let e := slopeG A B z k
  let c := rightG A B y v h
  let f := rightG A B z w k
  refine vanishing_factor (d:=fun x => a x*e x-b x*d x) (U:=fun x => c x*e x-b x*f x)
    (V:=fun x => a x*f x-c x*d x) hne he ?_ ?_ ?_ ?_
  · intro x
    unfold b c e f slopeG rightG euler drift
    fun_prop
  · intro x
    unfold a c d f rightG euler drift
    fun_prop
  · intro x
    unfold a b d e slopeG euler drift
    fun_prop
  filter_upwards [he₁,he₂] with x hx hx'
  exact cramer_data (row hx) (row hx')

lemma forced_residue {y z h k : ℂ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (he : euler A B 0 y ^ 2 * slopeG A B z k 0 - slopeG A B y h 0 * euler A B 0 z ^ 2 = 0) :
    k + 3/z = h + 3/y := by
  have e : 2*A*B^3*y^2*z^2*((k + 3/z)-(h + 3/y)) = 0 := by
    rw [← he]
    unfold slopeG euler drift
    field_simp
    ring
  have hf : 2*A*B^3*y^2*z^2 ≠ 0 := by positivity
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hf)

end Heat.Helmholtz.Hol
