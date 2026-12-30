module

public import Heat.Helmholtz.NullProjection
public import Heat.Helmholtz.NullWirtinger

@[expose] public section

/-! Exclusion of a real horizontal slope at generic rank three. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point} {a b c m n p q r P Q : Frac o} {μ ν ρ : ℝ}

lemma Ratio.real_transport (h : Ratio a b P 0) (hv : Vertical P) :
    T a b P = 0 ∧ T a b (Z b - P*Z a) = 0 := by
  have hj : Jac a b = 0 := by rw [h.jac,neg_zero,zero_mul]
  have hx : X b = P*X a := by simpa using h.dx
  have hy : Y b = P*Y a := by simpa using h.dy
  have h₁ : X (Z b - P*Z a) = Z P*X a := by
    rw [X_sub,X_mul,hv.1,← ZX,← ZX,hx,Z_mul]
    ring
  have h₂ : Y (Z b - P*Z a) = Z P*Y a := by
    rw [Y_sub,Y_mul,hv.2,← ZY,← ZY,hy,Z_mul]
    ring
  refine ⟨by rw [hv.transport,hj,zero_mul],?_⟩
  rw [T,h₁,h₂,hx,hy,hj]
  ring

lemma Ratio.real_normal (h : Ratio a b P 0) (hv : Vertical P) :
    P^2 * T a b (G a a) - 2*P*T a b (G a b) + T a b (G b b) = 0 := by
  have he : P^2*G a a - 2*P*G a b + G b b = (Z b - P*Z a)^2 := by
    unfold G
    rw [h.dx,h.dy]
    ring
  obtain ⟨h₁,h₂⟩ := h.real_transport hv
  have hh := congrArg (T a b) he
  simp only [T_add,T_sub,T_mul,T_sq,T_two,h₁,h₂,mul_zero,zero_mul,zero_add,add_zero] at hh
  exact hh

theorem Ratio.imag_ne (h : Ratio a b P Q) (hv : Vertical P) (hp : Profile a b c m n p q r)
    (ht : Trace a b p q r) (hw : Wave a b c μ ν ρ) (hr : Three a b) : Q ≠ 0 := by
  intro he
  subst Q
  have h₀ : p + 2*q*P + r*P^2 = 0 := by simpa using h.reduced ht
  have hq : q+r*P ≠ 0 := by
    intro hh
    apply hp.inv
    linear_combination r*h₀ - (q+r*P)*hh
  have h₁ := h.real_normal hv
  have h₂ := hp.basic hw
  have h₃ : T a b (G a b) = P*T a b (G a a) := by
    apply sub_eq_zero.mp
    refine (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (by norm_num : (2:Frac o) ≠ 0) hq)
    linear_combination h₂ - r*h₁ - T a b (G a a)*h₀
  have h₄ : T a b (G b b) = P^2*T a b (G a a) := by
    rw [h₃] at h₁
    linear_combination h₁
  apply hr
  simp only [Parallel,h₃,h₄,T_mul,T_sq,(h.real_transport hv).1,mul_zero,zero_mul,zero_add]
  exact ⟨by ring,by ring,by ring⟩

lemma Ratio.jac_ne (h : Ratio a b P Q) (hq : Q ≠ 0) : Jac a b ≠ 0 := by
  rw [h.jac]
  exact mul_ne_zero (neg_ne_zero.mpr hq) (sum_sq_ne h.nonzero)

end Heat.Helmholtz.Null
