module

public import Heat.Helmholtz.NullGeometry

@[expose] public section

/-! Transport along the common fibre and the projected eigenfunction equation. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point} {a b c m n p q r P Q : Frac o} {μ ν ρ : ℝ}

lemma T_add (a b f g : Frac o) : T a b (f+g) = T a b f + T a b g := by
  simp only [T,X_add,Y_add,Z_add]
  ring

lemma T_sub (a b f g : Frac o) : T a b (f-g) = T a b f - T a b g := by
  simp only [T,X_sub,Y_sub,Z_sub]
  ring

lemma T_mul (a b f g : Frac o) : T a b (f*g) = T a b f * g + f * T a b g := by
  simp only [T,X_mul,Y_mul,Z_mul]
  ring

lemma T_sq (a b f : Frac o) : T a b (f^2) = 2*f*T a b f := by
  rw [pow_two,T_mul]
  ring

lemma T_two (a b : Frac o) : T a b 2 = 0 := by simp [T]
lemma T_zero (a b : Frac o) : T a b 0 = 0 := by simp [T]
lemma T_const (a b : Frac o) (r : ℝ) : T a b (C o r) = 0 := by simp [T]

lemma T_left (a b : Frac o) : T a b a = 0 := by unfold T Jac; ring
lemma T_right (a b : Frac o) : T a b b = 0 := by unfold T Jac; ring

lemma Vertical.transport (h : Vertical p) (a b : Frac o) :
    T a b p = Jac a b * Z p := by simp [T,h.1,h.2]

lemma T_of (h : ∀ u : Point, dir u c = m*dir u a + n*dir u b) : T a b c = 0 := by
  have hx : X c = m*X a + n*X b := h _
  have hy : Y c = m*Y a + n*Y b := h _
  have hz : Z c = m*Z a + n*Z b := h _
  unfold T Jac
  rw [hx,hy,hz]
  ring

lemma Profile.second (h : Profile a b c m n p q r) (u : Point) :
    dir u (dir u c) = m*dir u (dir u a) + n*dir u (dir u b) +
      (p*(dir u a*dir u a) + 2*q*(dir u a*dir u b) + r*(dir u b*dir u b)) := by
  rw [h.dc,dir_add,dir_mul,dir_mul,h.dm,h.dn]
  ring

lemma Profile.project (h : Profile a b c m n p q r) (w : Wave a b c μ ν ρ) :
    p * G a a + 2*q * G a b + r * G b b = C o ρ*c - m*(C o μ*a) - n*(C o ν*b) := by
  rw [← w.cEq,← w.bEq,← w.aEq]
  unfold G lap X Y Z
  rw [h.second,h.second,h.second]
  ring

lemma Profile.basic (h : Profile a b c m n p q r) (w : Wave a b c μ ν ρ) :
    p*T a b (G a a) + 2*q*T a b (G a b) + r*T a b (G b b) = 0 := by
  have he := congrArg (T a b) (h.project w)
  simp only [T_add,T_sub,T_mul,T_const,T_two,T_left,T_right,h.dp,h.dq,h.dr,
    T_of h.dc,T_of h.dm,T_of h.dn,zero_mul,mul_zero,add_zero,zero_add,sub_zero] at he
  exact he

lemma Ratio.jac (h : Ratio a b P Q) : Jac a b = -Q*((X a)^2+(Y a)^2) := by
  rw [Jac,h.dx,h.dy]
  ring

end Heat.Helmholtz.Null
