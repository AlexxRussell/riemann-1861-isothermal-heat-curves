module

public import Heat.Helmholtz.NullOscillator

@[expose] public section

/-! Both horizontal derivatives preserve the projective Hessian direction. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point} {a b c m n p q r P Q A B : Frac o} {μ ν ρ : ℝ}

def Scales (p q r : Frac o) (v : Point) : Prop :=
  ∃ t : Frac o, dir v p = t*p ∧ dir v q = t*q ∧ dir v r = t*r

lemma scaled {v : Point} (hd : p*r-q^2 ≠ 0)
    (h : p + 2*q*A + r*B = 0) (k : 2*q*Z A + r*Z B = 0)
    (hn : Z A ≠ 0 ∨ Z B ≠ 0) (ha : dir v A = 0) (hb : dir v B = 0) :
    Scales p q r v := by
  have h₁ := congrArg (dir v) h
  have h₂ := congrArg (dir v) k
  have he : dir v (Z A) = 0 := by rw [Z,dir_comm,ha,dir_zero]
  have hf : dir v (Z B) = 0 := by rw [Z,dir_comm,hb,dir_zero]
  simp only [dir_add,dir_mul,dir_zero,dir_two,ha,hb,he,hf,zero_mul,mul_zero,zero_add,add_zero] at h₁ h₂
  have hc : dir v q * r - dir v r * q = 0 := by
    rcases hn with hn | hn
    · refine (mul_eq_zero.mp ?_).resolve_left hn
      linear_combination (r*h₂-dir v r*k)/2
    refine (mul_eq_zero.mp ?_).resolve_left hn
    linear_combination dir v q*k-q*h₂
  have ht : ∃ t, dir v q = t*q ∧ dir v r = t*r := by
    by_cases hr : r = 0
    · have hq : q ≠ 0 := fun e => hd (by rw [e,hr]; ring)
      refine ⟨dir v q / q,(div_mul_cancel₀ _ hq).symm,?_⟩
      field_simp
      linear_combination -hc
    refine ⟨dir v r / r,?_,(div_mul_cancel₀ _ hr).symm⟩
    field_simp
    linear_combination hc
  obtain ⟨t,hq,hr⟩ := ht
  refine ⟨t,?_,hq,hr⟩
  rw [hq,hr] at h₁
  linear_combination h₁-t*h

lemma projective (hp : Profile a b c m n p q r) (hj : Jac a b ≠ 0)
    (ha : Vertical A) (hb : Vertical B) (hn : Z A ≠ 0 ∨ Z B ≠ 0)
    (he : p + 2*q*A + r*B = 0) : Scales p q r (axis 0) ∧ Scales p q r (axis 1) := by
  have ht := congrArg (T a b) he
  simp only [T_add,T_mul,T_two,T_zero,hp.dp,hp.dq,hp.dr,ha.transport,hb.transport,
    zero_mul,mul_zero,add_zero,zero_add] at ht
  have hk : 2*q*Z A + r*Z B = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hj
    linear_combination ht
  exact ⟨scaled hp.inv he hk hn ha.1 hb.1,scaled hp.inv he hk hn ha.2 hb.2⟩

theorem Ratio.projective (h : Ratio a b P Q) (hp : Profile a b c m n p q r)
    (ht : Trace a b p q r) (he : Oscillator a b c μ ν ρ)
    (hv : Vertical P) (hw : Vertical Q) (hq : Q ≠ 0) :
    Scales p q r (axis 0) ∧ Scales p q r (axis 1) := by
  have h₀ : Vertical (P^2+Q^2) := by
    rw [pow_two,pow_two]
    exact (hv.mul hv).add (hw.mul hw)
  have hn : Z P ≠ 0 ∨ Z (P^2+Q^2) ≠ 0 := by
    by_contra! hz
    have hu := (h.nonstationary he hq).resolve_left (not_ne_iff.mpr hz.1)
    apply mul_ne_zero (mul_ne_zero (by norm_num : (2:Frac o) ≠ 0) hq) hu
    simpa only [Z_add,Z_sq,hz.1,mul_zero,zero_add] using hz.2
  exact Null.projective hp (h.jac_ne hq) hv h₀ hn (h.reduced ht)

end Heat.Helmholtz.Null
