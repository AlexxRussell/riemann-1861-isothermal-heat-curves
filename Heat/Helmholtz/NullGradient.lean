module

public import Heat.Helmholtz.NullGenerator

@[expose] public section

/-! Horizontal differentials in the basis da, db. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point} {a b c f g u v s t m n p q r : Frac o} {μ ν ρ : ℝ}

structure Grad (a b f u v : Frac o) : Prop where
  dx : X f = u*X a+v*X b
  dy : Y f = u*Y a+v*Y b

lemma Generated.grad (h : Generated a b f u v) : Grad a b f u v := ⟨h.dx,h.dy⟩
lemma Profile.grad (h : Profile a b c m n p q r) : Grad a b c m n := ⟨h.dc _,h.dc _⟩
lemma Profile.first (h : Profile a b c m n p q r) : Grad a b m p q := ⟨h.dm _,h.dm _⟩
lemma Profile.second_grad (h : Profile a b c m n p q r) : Grad a b n q r := ⟨h.dn _,h.dn _⟩

lemma Grad.left (a b : Frac o) : Grad a b a 1 0 := ⟨by ring,by ring⟩
lemma Grad.right (a b : Frac o) : Grad a b b 0 1 := ⟨by ring,by ring⟩

lemma Grad.unique (h : Grad a b f u v) (k : Grad a b f s t) (hj : Jac a b ≠ 0) :
    u = s ∧ v = t := by
  have hx := h.dx.symm.trans k.dx
  have hy := h.dy.symm.trans k.dy
  unfold Jac at hj
  constructor <;> apply sub_eq_zero.mp <;> refine (mul_eq_zero.mp ?_).resolve_left hj
  · linear_combination Y b * hx - X b * hy
  linear_combination X a * hy - Y a * hx

lemma Grad.congr (h : Grad a b f u v) (he : f = g) : Grad a b g u v := he ▸ h

lemma Grad.add (h : Grad a b f u v) (k : Grad a b g s t) :
    Grad a b (f+g) (u+s) (v+t) := by
  constructor
  · rw [X_add,h.dx,k.dx]
    ring
  rw [Y_add,h.dy,k.dy]
  ring

lemma Grad.scale (h : Grad a b f u v) (k : Vertical g) : Grad a b (g*f) (g*u) (g*v) := by
  constructor
  · rw [X_mul,h.dx,k.1]
    ring
  rw [Y_mul,h.dy,k.2]
  ring

lemma Grad.shift (h : Grad a b f m n) (ha : Generated a b (Z a) u v) (hb : Generated a b (Z b) s t) :
    Grad a b (Z f) (Z m + m*u + n*s) (Z n + m*v + n*t) := by
  constructor
  · rw [← ZX,h.dx,Z_add,Z_mul,Z_mul,ZX,ZX,ha.dx,hb.dx]
    ring
  rw [← ZY,h.dy,Z_add,Z_mul,Z_mul,ZY,ZY,ha.dy,hb.dy]
  ring

structure Riccati (u v s t : Frac o) (μ ν : ℝ) : Prop where
  i : Z u + u*u + v*s = C o μ
  j : Z v + u*v + v*t = 0
  k : Z s + s*u + t*s = 0
  l : Z t + s*v + t*t = C o ν

lemma Oscillator.riccati (he : Oscillator a b c μ ν ρ)
    (ha : Generated a b (Z a) u v) (hb : Generated a b (Z b) s t) (hj : Jac a b ≠ 0) :
    Riccati u v s t μ ν := by
  obtain ⟨h₁,h₂⟩ := ((ha.grad.shift ha hb).congr he.aEq).unique
    ((Grad.left a b).scale (Vertical.c μ)) hj
  obtain ⟨h₃,h₄⟩ := ((hb.grad.shift ha hb).congr he.bEq).unique
    ((Grad.right a b).scale (Vertical.c ν)) hj
  exact ⟨by simpa using h₁,by simpa using h₂,by simpa using h₃,by simpa using h₄⟩

end Heat.Helmholtz.Null
