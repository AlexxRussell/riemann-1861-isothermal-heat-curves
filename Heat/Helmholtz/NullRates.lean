module

public import Heat.Helmholtz.NullDiagonal

@[expose] public section

/-! Separation of the three distinct vertical rates in the null trace. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point} {a b m n p q r u v f g k : Frac o} {α β μ ν ρ : ℝ}

lemma separate (hu : Z u = 0) (hv : Z v = 0) (hn : u ≠ v) (he : f+g+k = 0)
    (hf : Z f = (u+u)*f) (hg : Z g = (u+v)*g) (hk : Z k = (v+v)*k) :
    f = 0 ∧ g = 0 ∧ k = 0 := by
  have h₁ := congrArg Z he
  simp only [Z_add,Z_zero,hf,hg,hk] at h₁
  have h₂ := congrArg Z h₁
  simp only [Z_add,Z_zero,Z_mul,hf,hg,hk,hu,hv] at h₂
  have hd := pow_ne_zero 2 (sub_ne_zero.mpr hn)
  have ha : f = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hd
    linear_combination (h₂ - (u+3*v)*h₁ + 2*v*(u+v)*he)/2
  have hb : g = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left hd
    linear_combination -h₂ + 2*(u+v)*h₁ - 4*u*v*he
  exact ⟨ha,hb,by simpa only [ha,hb,zero_add] using he⟩

def hor (a b : Frac o) := X a*X b + Y a*Y b

def Expands (a u : Frac o) : Prop := Z (X a) = u*X a ∧ Z (Y a) = u*Y a

lemma Expands.dot (ha : Expands a u) (hb : Expands b v) (hp : Z p = 0) :
    Z (p*hor a b) = (u+v)*(p*hor a b) := by
  simp only [hor,Z_mul,Z_add,ha.1,ha.2,hb.1,hb.2,hp]
  ring

lemma Diagonal.growth (h : Diagonal a b m n p q r α β μ ν ρ) :
    Expands a (C o α) ∧ Expands b (C o β) := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [ZX,h.left.dx,zero_mul,add_zero]
  · rw [ZY,h.left.dy,zero_mul,add_zero]
  · rw [ZX,h.right.dx,zero_mul,zero_add]
  rw [ZY,h.right.dy,zero_mul,zero_add]

theorem Diagonal.cross (h : Diagonal a b m n p q r α β μ ν ρ)
    (ht : Trace a b p q r) (hj : Jac a b ≠ 0) (hm : μ ≠ ν) (hh : p*r-q^2 ≠ 0)
    (hp : Z p = 0) (hq : Z q = 0) (hr : Z r = 0) : p = 0 ∧ q ≠ 0 ∧ r = 0 ∧ hor a b = 0 := by
  have he : p*hor a a + 2*q*hor a b + r*hor b b = 0 := by
    simpa only [Trace,hor,pow_two] using ht
  have hn : α ≠ β := fun h₀ => hm (h.square₁.symm.trans ((congrArg (·^2) h₀).trans h.square₂))
  obtain ⟨ha,hb⟩ := h.growth
  obtain ⟨h₁,h₂,h₃⟩ := separate (Z_C _) (Z_C _) ((C o).injective.ne hn) he
    (ha.dot ha hp) (ha.dot hb (by rw [Z_mul,Z_two,hq,zero_mul,mul_zero,add_zero])) (hb.dot hb hr)
  have aux {x : Frac o} (h : X x ≠ 0 ∨ Y x ≠ 0) : hor x x ≠ 0 := by
    simpa only [hor,pow_two] using sum_sq_ne h
  have hn₁ : hor a a ≠ 0 := by
    apply aux
    by_contra! hz
    exact hj (by rw [Jac,hz.1,hz.2]; ring)
  have hn₂ : hor b b ≠ 0 := by
    apply aux
    by_contra! hz
    exact hj (by rw [Jac,hz.1,hz.2]; ring)
  have hp₀ := (mul_eq_zero.mp h₁).resolve_right hn₁
  have hr₀ := (mul_eq_zero.mp h₃).resolve_right hn₂
  have hqn : q ≠ 0 := fun hq₀ => hh (by rw [hp₀,hq₀]; ring)
  exact ⟨hp₀,hqn,hr₀,(mul_eq_zero.mp h₂).resolve_left (mul_ne_zero (by norm_num) hqn)⟩

lemma Diagonal.sum_sq (h : Diagonal a b m n p q r α β μ ν ρ) (hq : q ≠ 0) :
    (α+β)^2 = ρ := by
  apply (C o).injective
  rw [map_pow,map_add]
  apply mul_right_cancel₀ hq
  have ha : (C o α)^2 = C o μ := by rw [← map_pow,h.square₁]
  have hb : (C o β)^2 = C o ν := by rw [← map_pow,h.square₂]
  linear_combination -h.second.j + q*ha + q*hb

end Heat.Helmholtz.Null
