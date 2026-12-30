module

public import Heat.Helmholtz.WitnessPowerThirdPeak

@[expose] public section

/-! At α = 0 the curvature minor factors into two affine terms. Its two exceptional loci follow exactly. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Power

namespace Third

variable (a : Coeff)

def flat := a.α = 0 ∧ a.β = -2 ∧ a.γ = 0
def reduced := a.α = 0 ∧ a.β = -3/2 ∧ a.γ^2 = 6*a.δ
def admissible := ¬ flat a ∧ ¬ reduced a

def R := 6*(a.β+2)
def S := 2*a.β+3
def factor (x : ℝ) := R a*S a - 2*R a*(-2*S a*x + 2*a.δ-S a) + 2*S a^2 + 2*a.γ^2

lemma shape {d : Data} {p : Point} {r s : ℝ}
    (hx : d.ux p = -2*s) (hz : d.vz p = r) (hl : d.l p = 0) (hX : d.X p = 0) (hY : d.Y p = 0) :
    d.minor 2 p = 2*d.v p^3*(r*s - 2*r*d.u p + 2*s^2 + 2*d.v p^2) := by
  norm_num [Data.minor,Data.WJ,Data.J,Data.M,Data.N,Data.s,hx,hz,hl,hX,hY]
  ring

lemma factorization (h : a.α = 0) (x z : ℝ) :
    (data a).minor 2 ![x,0,z] = 2*(R a*z+a.γ)^3 * factor a x := by
  rw [shape (r:=R a) (s:=S a) (by simp [data,P,h,S];ring)
    (by simp [data,h,R];ring) (by simp [data,h]) (by simp [data,h]) rfl]
  have hv : (data a).v ![x,0,z] = R a*z+a.γ := by
    simp only [data,v,h,R,Matrix.cons_val]
    ring
  rw [hv]
  congr 1
  simp [data,u,P,h,factor,R,S]
  ring

lemma select_z (h : a.α = 0) (ha : admissible a) : ∃ z, R a*z+a.γ ≠ 0 := by
  by_contra! hz
  apply ha.1
  have h₀ := hz 0
  have h₁ := hz 1
  unfold R at h₀ h₁
  exact ⟨h,by linarith,by linarith⟩

lemma select_x (h : a.α = 0) (ha : admissible a) : ∃ x, factor a x ≠ 0 := by
  by_contra! hx
  have h₀ := hx 0
  have h₁ := hx 1
  unfold factor at h₀ h₁
  have hz : R a * S a = 0 := by linear_combination (h₁-h₀)/4
  rcases mul_eq_zero.mp hz with hr|hs
  · have he : S a = -1 := by unfold R at hr;unfold S;linarith
    rw [hr,he] at h₀
    nlinarith [sq_nonneg a.γ]
  apply ha.2
  have he : R a = 3 := by unfold S at hs;unfold R;linarith
  rw [hs,he] at h₀
  exact ⟨h,by unfold S at hs;linarith,by linarith⟩

theorem complete (ha : admissible a) : Complete 2 (F a) 4 9 := by
  by_cases h : a.α = 0
  · obtain ⟨x,hx⟩ := select_x a h ha
    obtain ⟨z,hz⟩ := select_z a h ha
    have hm : (data a).minor 2 ![x,0,z] ≠ 0 := by
      rw [factorization a h]
      exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hz)) hx
    have ht := (tracks a).complete (profile a) ⟨![x,0,z],rfl,hm⟩
    norm_num at ht
    exact ht
  exact nonzero_alpha a h

end Third

end Power

end Heat.Helmholtz.Witness
