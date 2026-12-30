module

public import Heat.Helmholtz.NullGradient

@[expose] public section

/-! First and second horizontal derivatives of the vertical oscillator equation. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point} {a b c f g u v s t m n p q r : Frac o} {μ ν ρ : ℝ}

structure Force (m n u v s t : Frac o) (μ ν ρ : ℝ) : Prop where
  left : (C o ρ-C o μ)*m = Z (Z m) + (2*u)*Z m + (2*s)*Z n
  right : (C o ρ-C o ν)*n = Z (Z n) + (2*v)*Z m + (2*t)*Z n

lemma Oscillator.force (he : Oscillator a b c μ ν ρ) (hp : Profile a b c m n p q r)
    (ha : Generated a b (Z a) u v) (hb : Generated a b (Z b) s t) (hj : Jac a b ≠ 0) :
    Force m n u v s t μ ν ρ := by
  have hk := he.riccati ha hb hj
  obtain ⟨h₁,h₂⟩ := (((hp.grad.shift ha hb).shift ha hb).congr he.cEq).unique
    (hp.grad.scale (Vertical.c ρ)) hj
  simp only [Z_add,Z_mul] at h₁ h₂
  constructor
  · linear_combination -h₁ + m*hk.i + n*hk.k
  linear_combination -h₂ + m*hk.j + n*hk.l

lemma vertical_second (he : Oscillator a b c μ ν ρ)
    (hm : Z m = p*Z a+q*Z b) (h₁ : Z p = 0) (h₂ : Z q = 0) :
    Z (Z m) = p*(C o μ*a)+q*(C o ν*b) := by
  rw [hm,Z_add,Z_mul,Z_mul,h₁,h₂,zero_mul,zero_mul,zero_add,zero_add,he.aEq,he.bEq]

lemma Grad.z_linear (hm : Grad a b m p q) (hp : Z p = 0) (hq : Z q = 0)
    (ha : Generated a b (Z a) u v) (hb : Generated a b (Z b) s t) :
    Grad a b (Z m) (p*u+q*s) (p*v+q*t) := by
  simpa only [hp,hq,zero_add] using hm.shift ha hb

lemma grad_vertical_second (he : Oscillator a b c μ ν ρ)
    (hm : Z m = p*Z a+q*Z b) (h₁ : Z p = 0) (h₂ : Z q = 0)
    (hp : Vertical p) (hq : Vertical q) :
    Grad a b (Z (Z m)) (p*C o μ) (q*C o ν) := by
  rw [vertical_second he hm h₁ h₂]
  simpa only [mul_zero,mul_one,zero_add,add_zero] using
    ((((Grad.left a b).scale (Vertical.c μ)).scale hp).add
      (((Grad.right a b).scale (Vertical.c ν)).scale hq))

structure Coeffs (u v s t p q r : Frac o) (μ ν ρ : ℝ) : Prop where
  i : (C o ρ-C o μ)*p = p*C o μ + 2*u*(p*u+q*s) + 2*s*(q*u+r*s)
  j : (C o ρ-C o μ)*q = q*C o ν + 2*u*(p*v+q*t) + 2*s*(q*v+r*t)
  k : (C o ρ-C o ν)*q = q*C o μ + 2*v*(p*u+q*s) + 2*t*(q*u+r*s)
  l : (C o ρ-C o ν)*r = r*C o ν + 2*v*(p*v+q*t) + 2*t*(q*v+r*t)

theorem Force.coeffs (h : Force m n u v s t μ ν ρ) (he : Oscillator a b c μ ν ρ)
    (hp : Profile a b c m n p q r) (ha : Generated a b (Z a) u v)
    (hb : Generated a b (Z b) s t) (hj : Jac a b ≠ 0)
    (h₁ : Vertical p) (h₂ : Vertical q) (h₃ : Vertical r) :
    Coeffs u v s t p q r μ ν ρ := by
  have hz {w : Frac o} (hw : Vertical w) (h : T a b w = 0) : Z w = 0 := by
    rw [hw.transport] at h
    exact (mul_eq_zero.mp h).resolve_left hj
  have h₄ := hz h₁ hp.dp
  have h₅ := hz h₂ hp.dq
  have h₆ := hz h₃ hp.dr
  have hm := hp.first.z_linear h₄ h₅ ha hb
  have hn := hp.second_grad.z_linear h₅ h₆ ha hb
  have hM := grad_vertical_second he (hp.dm _) h₄ h₅ h₁ h₂
  have hN := grad_vertical_second he (hp.dn _) h₅ h₆ h₂ h₃
  obtain ⟨hi,hj'⟩ := ((hp.first.scale ((Vertical.c ρ).sub (Vertical.c μ))).congr h.left).unique
    ((hM.add (hm.scale (Vertical.two.mul ha.vm))).add (hn.scale (Vertical.two.mul hb.vm))) hj
  obtain ⟨hk,hl⟩ := ((hp.second_grad.scale ((Vertical.c ρ).sub (Vertical.c ν))).congr h.right).unique
    ((hN.add (hm.scale (Vertical.two.mul ha.vn))).add (hn.scale (Vertical.two.mul hb.vn))) hj
  exact ⟨hi,hj',hk,hl⟩

end Heat.Helmholtz.Null
