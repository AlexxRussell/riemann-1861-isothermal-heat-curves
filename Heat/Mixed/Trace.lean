module

public import Heat.Mixed.Rows

@[expose] public section

/-! Trace equations when the forcing term is nonzero. -/

noncomputable section
namespace Heat.Normal

variable {a b c s u d A P Q : ℝ}

lemma Row.denominators (r : Row a b c s u d A P Q) (hd : d ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    s-4*a ≠ 0 ∧ s-2*a-2*b ≠ 0 ∧ s-2*a-2*c ≠ 0 := by
  have hp := r.pure
  have hl := r.left
  have hr := r.right
  refine ⟨fun e => ?_,fun e => ?_,fun e => ?_⟩
  · rw [e,mul_zero,zero_mul] at hp
    exact mul_ne_zero hd (pow_ne_zero _ ha) hp.symm
  · rw [e,mul_zero,zero_mul] at hl
    exact mul_ne_zero (mul_ne_zero hd ha) hb hl.symm
  · rw [e,mul_zero,zero_mul] at hr
    exact mul_ne_zero (mul_ne_zero hd ha) hc hr.symm

lemma Row.rational_trace (r : Row a b c s u d A P Q) (hd : d ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    3*a/(s-4*a) + b/(s-2*a-2*b) + c/(s-2*a-2*c) = 1 - (12*u/d)*(s-2*a) := by
  obtain ⟨hp,hl,hr⟩ := r.denominators hd ha hb hc
  have h₁ : 3*a/(s-4*a) = 12*A/(d*a) := by
    rw [div_eq_div_iff hp (mul_ne_zero hd ha)]
    linear_combination -3*r.pure
  have h₂ : b/(s-2*a-2*b) = 2*P/(d*a) := by
    rw [div_eq_div_iff hl (mul_ne_zero hd ha)]
    linear_combination -r.left
  have h₃ : c/(s-2*a-2*c) = 2*Q/(d*a) := by
    rw [div_eq_div_iff hr (mul_ne_zero hd ha)]
    linear_combination -r.right
  rw [h₁,h₂,h₃,← add_div,← add_div,r.trace]
  field_simp

structure TraceEq (w x y z K : ℝ) : Prop where
  self : x ≠ 0
  left : x+y ≠ 0
  right : x+z ≠ 0
  eqn : (w+x)*(3/(2*x) + 1/(x+y) + 1/(x+z) + K) = 7

lemma Row.trace_eq (r : Row a b c s u d A P Q) (hd : d ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    TraceEq (s/2) (s/2-2*a) (s/2-2*b) (s/2-2*c) (24*u/d) := by
  obtain ⟨hp,hl,hr⟩ := r.denominators hd ha hb hc
  have ep : s/2-2*a ≠ 0 := by intro e; apply hp; linarith
  have el : s/2-2*a+(s/2-2*b) ≠ 0 := by intro e; apply hl; linarith
  have er : s/2-2*a+(s/2-2*c) ≠ 0 := by intro e; apply hr; linarith
  refine ⟨ep,el,er,?_⟩
  rw [show s/2+(s/2-2*a) = s-2*a by ring,show 2*(s/2-2*a) = s-4*a by ring,
    show s/2-2*a+(s/2-2*b) = s-2*a-2*b by ring,
    show s/2-2*a+(s/2-2*c) = s-2*a-2*c by ring]
  have e₁ : (s-2*a)*(3/(s-4*a)) = 3+2*(3*a/(s-4*a)) := by
    rw [← mul_div_assoc,← mul_div_assoc,div_eq_iff hp,add_mul,
      div_mul_cancel₀ _ hp]
    ring
  have e₂ : (s-2*a)*(1/(s-2*a-2*b)) = 1+2*(b/(s-2*a-2*b)) := by field_simp; ring
  have e₃ : (s-2*a)*(1/(s-2*a-2*c)) = 1+2*(c/(s-2*a-2*c)) := by field_simp; ring
  linear_combination e₁ + e₂ + e₃ + 2*r.rational_trace hd ha hb hc

namespace TraceEq
variable {w x y z K : ℝ}

lemma nonzero (e : TraceEq w x y z K) : w+x ≠ 0 := by
  have h := e.eqn
  intro he
  rw [he,zero_mul] at h
  norm_num at h

lemma expr (e : TraceEq w x y z K) :
    7/(w+x) = 3/(2*x) + 1/(x+y) + 1/(x+z) + K := by
  rw [div_eq_iff e.nonzero,mul_comm,e.eqn]

lemma pair (e : TraceEq w x y z K) (f : TraceEq w y z x K) (h : x ≠ y) :
    7/((w+x)*(w+y)) = 3/(2*x*y) + 1/((x+z)*(y+z)) := by
  have hx := e.self
  have hy := f.self
  have hxz := e.right
  have hyz := f.left
  have h₁ := e.nonzero
  have h₂ := f.nonzero
  have ef := f.expr
  rw [add_comm y x] at ef
  have a : (y-x)*(7/((w+x)*(w+y))) = 7/(w+x) - 7/(w+y) := by field_simp; ring
  have b : (y-x)*(3/(2*x*y)) = 3/(2*x)-3/(2*y) := by field_simp
  have c : (y-x)*(1/((x+z)*(y+z))) = 1/(x+z)-1/(y+z) := by field_simp; ring
  apply mul_left_cancel₀ (sub_ne_zero.mpr h.symm)
  rw [a,mul_add,b,c,e.expr,ef]
  ring

end TraceEq
end Heat.Normal
