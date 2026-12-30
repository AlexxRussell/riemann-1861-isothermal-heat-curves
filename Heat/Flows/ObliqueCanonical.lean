module

public import Heat.Flows.ObliqueInvariants

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

namespace Oblique
variable {α β γ δ ρ σ τ : ℝ} {θ : Scalar}
  {P Q T G H : ℝ → ℝ}

variable {N : Relations}

local notation "z₀" => Heat.Weighted.Z
variable {G₀ : Labels → ℝ} {v q : Labels}

/-- The three parameters left after integrating the speed and acceleration ODEs. -/
def canonical (α k l : ℝ) : Relations where
  p s := α*s^2
  t s := -k*s^2 - α*l*s^4
  m s := 2*α*s
  n s := -k*s - 2*α*l*s^3
  l s := l*s

lemma canonical_smooth (α k l s : ℝ) : (canonical α k l).smooth s := by
  unfold Relations.smooth canonical
  refine ⟨?_,?_,?_,?_,?_⟩ <;> fun_prop

lemma Ode.evaluate (h : Ode N s) (ha : N.scale s = α) (hl : N.ratio s = l)
    (he : -α * N.energy s = k) :
    N.p s = α*N.shift s^2 ∧ N.l s = l*N.shift s ∧
    N.m s = 2*α*N.shift s ∧ N.t s = -k*N.shift s^2 - α*l*N.shift s^4 ∧
    N.n s = -k*N.shift s - 2*α*l*N.shift s^3 := by
  have hp := (div_eq_iff (pow_ne_zero 2 h.shift_ne)).mp ha
  have hl' := (div_eq_iff h.shift_ne).mp hl
  have hm : N.m s = 2*α*N.shift s := by
    rw [h.angular]
    apply mul_left_cancel₀ h.shift_ne
    linear_combination h.weight + 2*hp
  have ht : N.t s = -k*N.shift s^2 - α*l*N.shift s^4 := by
    rw [← he,Relations.energy,hl']
    have hh : α*N.shift s^2*(N.t s / N.p s) = N.t s := by
      rw [← hp,mul_div_cancel₀ _ h.leading]
    linear_combination -hh
  refine ⟨hp,hl',hm,ht,?_⟩
  have hd := h.drive
  rw [← h.angular,hm,← h.normal,ht,hl',hp] at hd
  apply mul_left_cancel₀ h.leading
  rw [hp]
  linear_combination -hd/2

end Oblique
end Circular
end Transnormal
end Heat.Flows
