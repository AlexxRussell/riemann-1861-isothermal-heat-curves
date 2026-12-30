module

public import Heat.Weighted.Dynamics

@[expose] public section

/-! The Gaussian from the cylindrical example. Its first spatial jet
spans exactly off the level s = 0. -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


def gaussian : Profile := fun t z => exp (-(z^2)/(8*t)) / √t
def pulse := heat gaussian 0

variable {t v z : ℝ} {I J : Set ℝ} {x : Point}

lemma gaussian_pos (ht : 0 < t) (z : ℝ) : 0 < gaussian t z :=
  div_pos (exp_pos _) (sqrt_pos.mpr ht)

lemma gaussian_smooth (t : ℝ) : ContDiff ℝ 2 (gaussian t) := by
  unfold gaussian
  fun_prop

lemma gaussian_spatial (ht : 0 < t) (z : ℝ) :
    HasDerivAt (gaussian t) (-z/(4*t) * gaussian t z) z := by
  have hd : HasDerivAt (fun w => exp (-(w^2)/(8*t)))
      (-z/(4*t)*exp (-(z^2)/(8*t))) z := by
    convert (show HasDerivAt (fun w : ℝ => -(w^2)/(8*t)) (-(2*z)/(8*t)) z from by
      compute_derivative).exp using 1
    field_simp
    ring
  exact (hd.div_const (√t)).congr_deriv (by unfold gaussian; ring)

lemma gaussian_deriv (ht : 0 < t) :
    deriv (gaussian t) = fun z => -z/(4*t) * gaussian t z :=
  funext fun z => (gaussian_spatial ht z).deriv

lemma gaussian_temporal (ht : 0 < t) (z : ℝ) :
    HasDerivAt (fun τ => gaussian τ z) ((z^2 - 4*t)/(8*t^2) * gaussian t z) t := by
  have he : HasDerivAt (fun τ : ℝ => -(z^2)/(8*τ)) (z^2/(8*t^2)) t := by
    have hd := (hasDerivAt_const t (-(z^2))).fun_div ((hasDerivAt_id' t).const_mul 8)
      (by positivity)
    exact hd.congr_deriv (by field_simp; ring)
  refine (he.exp.fun_div (hasDerivAt_sqrt ht.ne') (sqrt_pos.mpr ht).ne').congr_deriv ?_
  unfold gaussian
  have hs := sqrt_pos.mpr ht
  field_simp
  rw [sq_sqrt ht.le]
  ring

lemma gaussian_second (ht : 0 < t) (z : ℝ) :
    2 * deriv (deriv (gaussian t)) z = (z^2 - 4*t)/(8*t^2) * gaussian t z := by
  rw [gaussian_deriv ht]
  have hd := (((hasDerivAt_id' z).neg.div_const (4*t)).fun_mul (gaussian_spatial ht z)).deriv
  simp only [Pi.neg_apply] at hd
  rw [hd]
  field_simp
  ring

theorem gaussian_heat (hi : I ⊆ Ioi (0:ℝ)) : OneDim gaussian J I := by
  refine ⟨fun t _ _ _ => (gaussian_smooth t).contDiffAt,?_⟩
  intro t ht z _
  rw [gaussian_second (hi ht)]
  exact gaussian_temporal (hi ht) z

lemma gaussian_jet (ho : IsOpen I) (hi : I.Nonempty) (hp : I ⊆ Ioi (0:ℝ)) :
    JetSpans gaussian I z ↔ z ≠ 0 := by
  constructor
  · rintro ⟨t,ht,v,hv,h⟩ rfl
    rw [gaussian_deriv (hp ht),gaussian_deriv (hp hv)] at h
    simp at h
  · intro hz
    obtain ⟨a,b,hab,hsub⟩ := ho.exists_Ioo_subset hi
    obtain ⟨t,ht,ht'⟩ := exists_between hab
    obtain ⟨v,hv,hv'⟩ := exists_between ht'
    have h₁ := hsub (show t ∈ Ioo a b from ⟨ht,ht'⟩)
    have h₂ := hsub (show v ∈ Ioo a b from ⟨ht.trans hv,hv'⟩)
    have h₃ : 0 < t := hp h₁
    have h₄ : 0 < v := hp h₂
    refine ⟨t,h₁,v,h₂,?_⟩
    rw [gaussian_deriv h₃,gaussian_deriv h₄]
    have hg := gaussian_pos h₃ z
    have hh := gaussian_pos h₄ z
    intro he
    field_simp at he
    rw [mul_zero] at he
    exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hg.ne' hz) hh.ne')
      (sub_ne_zero.mpr (neg_lt_neg hv).ne')) he

theorem pulse_spanning (ho : IsOpen I) (hi : I.Nonempty) (hp : I ⊆ Ioi (0:ℝ))
    (hx : x ∈ upper) : Spanning pulse I x ↔ s x ≠ 0 := by
  exact (spanning_iff hx (fun t _ => (gaussian_smooth t).contDiffAt)).trans
    (gaussian_jet ho hi hp)

lemma pulse_pos (ht : 0 < t) (hx : x ∈ upper) : 0 < pulse t x := by
  rw [pulse,heat,add_zero]
  exact mul_pos (H_pos hx) (gaussian_pos ht _)

lemma pulse_time (ht : 0 < t) (x : Point) :
    HasDerivAt (fun v => pulse v x) (((s x)^2 - 4*t)/(8*t^2) * pulse t x) t := by
  refine (((gaussian_temporal ht (s x)).const_mul (H x)).add_const 0).congr_deriv ?_
  rw [pulse,heat]
  ring

theorem pulse_analytic :
    AnalyticOnNhd ℝ (fun x : ℝ × Point => pulse x.1 x.2) (Ioi 0 ×ˢ upper) := by
  rintro ⟨t,p⟩ ⟨ht,hp⟩
  change 0 < t at ht
  have hh : ContDiffAt ℝ ⊤ (fun x : ℝ × Point => H x.2) (t,p) :=
    (analytic_H hp).comp (t,p) (by fun_prop : ContDiffAt ℝ ⊤ Prod.snd (t,p))
  have hs : ContDiffAt ℝ ⊤ (fun x : ℝ × Point => s x.2) (t,p) :=
    (analytic_s hp).comp (t,p) (by fun_prop : ContDiffAt ℝ ⊤ Prod.snd (t,p))
  have h₁ : ContDiffAt ℝ ⊤ (fun x : ℝ × Point => x.1) (t,p) := by fun_prop
  apply ContDiffAt.analyticAt
  exact (hh.mul (((((hs.pow 2).neg).div (contDiffAt_const.mul h₁)
    (mul_ne_zero (by norm_num : (8:ℝ) ≠ 0) ht.ne')).exp).div (h₁.sqrt ht.ne')
    (sqrt_pos.mpr ht).ne')).add contDiffAt_const

theorem pulse_basic {B : Set Point} (hB : B ⊆ upper) (hi : I ⊆ Ioi (0:ℝ)) :
    BasicFlow B I pulse :=
  ⟨caloric hB (gaussian_heat hi) 0,fun t _ => basic_heat hB _ t 0⟩

theorem pulse_zero_level (ho : IsOpen I) (hi : I.Nonempty) (hp : I ⊆ Ioi (0:ℝ)) :
    ![0,1,-1] ∈ upper ∧ ¬ Spanning pulse I ![0,1,-1] := by
  have hx : ![0,1,-1] ∈ upper := by simp [upper]
  exact ⟨hx,by rw [pulse_spanning ho hi hp hx]; norm_num [s,r]⟩

end Heat.Weighted
