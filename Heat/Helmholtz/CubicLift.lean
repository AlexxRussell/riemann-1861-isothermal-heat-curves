module

public import Heat.Helmholtz.CubicGeometry
public import Heat.Helmholtz.CubicMass
public import Heat.Helmholtz.InverseArc

@[expose] public section

/-! A regular imaginary component provides a height parameter
on the connected fibre through the inverse branch. -/

noncomputable section
namespace Heat.Helmholtz.Hol.Cube
open Complex Set Filter Flows Matrix
open scoped ComplexConjugate
open scoped Topology ContDiff


variable {h l : ℂ → ℂ} {z : ℂ} {B : Set Point} {c d t : ℝ}

def lift (l : ℂ → ℂ) (c d : ℝ) (z : ℂ) (t : ℝ) :=
  point (l (path c z t)) (d+t)

lemma lift_zero (hz : z.im ≠ 0) : lift l c d z 0 = point (l z) d := by
  simp [lift,path_zero c hz]

lemma cont_path (c : ℝ) (hz : z.im ≠ 0) :
    ∀ᶠ t in 𝓝 0, ContinuousAt (path c z) t := by
  filter_upwards [(imag_diff c hz).eventually (by simp)] with t ht
  have h := ht.continuousAt
  unfold path wave
  fun_prop

lemma path_tendsto (c : ℝ) (hz : z.im ≠ 0) : Tendsto (path c z) (𝓝 0) (𝓝 z) := by
  simpa only [path_zero c hz] using (cont_path c hz).self_of_nhds.tendsto

lemma path_re (c : ℝ) (z : ℂ) (t : ℝ) : (path c z t).re = Real.exp (-t)*z.re := by
  simp [path,wave,-ofReal_exp]

lemma path_im (c : ℝ) (z : ℂ) (t : ℝ) : (path c z t).im = imag c z.im t := by
  simp [path,wave,-ofReal_exp]

lemma stationary (hz : z.im ≠ 0) (c d : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), Real.exp (d+t)*(path c z t).re = Real.exp d*z.re ∧
      Real.exp (d+t)^2*((path c z t).re^2-(path c z t).im^2+c) =
      Real.exp d^2*(z.re^2-z.im^2+c) := by
  filter_upwards [imag_sq c hz] with t ht
  rw [path_re,path_im,ht,← mul_assoc,← Real.exp_add,add_neg_cancel_right]
  refine ⟨rfl,?_⟩
  rw [show -2*t = -t + -t by ring,Real.exp_add (-t),Real.exp_add d t,Real.exp_neg]
  have h := Real.exp_ne_zero t
  field_simp
  ring

lemma lift_arc_cube (ho : IsOpen B) (hp : point (l z) d ∈ B)
    (hz : z.im ≠ 0) (he : ∀ᶠ y in 𝓝 z, LocalBranch h l y) :
    ∀ᶠ t in 𝓝 0, lift l c d z t ∈ arc (inputA h) (inputB c h) B (point (l z) d) := by
  have hh := (path_tendsto c hz).eventually he
  apply curve_in_arc ho hp (lift_zero hz)
  · filter_upwards [hh,cont_path c hz] with t ht ht'
    exact point_cont (ht.1.continuousAt.comp ht') (continuousAt_const.add continuousAt_id)
  filter_upwards [hh,stationary hz c d] with t ht hs
  rw [first_value,second_value,first_value,second_value,lift,proj_point,proj_point,
    ht.2.2.1,he.self_of_nhds.2.2.1]
  exact hs

lemma wave_from_cube_rank (ho : IsOpen B) (hp : point (l z) d ∈ B)
    (hc : c ≠ 0) (hz : z.im ≠ 0) (he : ∀ᶠ y in 𝓝 z, LocalBranch h l y)
    (hr : arcRank (inputA h) (inputB c h) B (point (l z) d) ≤ 2) :
    TwoWave 1 2 (cubeMass c (deriv l) z) := by
  let F := fun t => normSq (deriv l (path c z t))
  let a := inputA h (point (l z) d)
  let b := inputB c h (point (l z) d)
  have hF : cubeMass c (deriv l) z = fun t => (F t:ℂ) := funext fun _ => mul_conj _
  rw [hF]
  refine two_wave_of_shear (γ:=lift l c d z) (c:=a^2) (d:=4*b^2-4*(2*a^2-b)*a^2)
    (i:=Real.exp d^2) (j:=4*c*Real.exp (2*d)^2)
    (4*(2*a^2-b)) hr (by norm_num) (by positivity)
    (mul_ne_zero (mul_ne_zero (by norm_num) hc) (by positivity)) ?_
  filter_upwards [lift_arc_cube (c:=c) ho hp hz he,(path_tendsto c hz).eventually he]
    with t ht hb
  refine ⟨ht,by simpa [F] using hb.nonzero,?_⟩
  have h' : AnalyticAt ℂ h (proj (lift l c d z t)) := by
    rw [lift,proj_point]
    exact hb.2.1
  obtain ⟨_,ha,hb'⟩ := on_arc ht
  constructor
  · rw [first_gram c h',ha,lift,proj_point]
    exact congrArg (a^2 + ·) (by simpa only [one_mul] using! gram_scale hb 1 d t)
  unfold shear
  rw [show a = inputA h (lift l c d z t) from ha.symm,
    show b = inputB c h (lift l c d z t) from hb'.symm,last_gram c h',lift,proj_point]
  have hs := congrArg (4*c*·) (gram_scale hb 2 d t)
  exact congrArg (_+·) (by simpa only [← mul_div_assoc,← mul_assoc] using! hs)

end Heat.Helmholtz.Hol.Cube
