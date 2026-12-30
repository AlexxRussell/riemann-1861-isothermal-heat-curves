module

public import Heat.Helmholtz.NullRates

@[expose] public section

/-! Elimination of the affine terms in the product profile. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point} {a b c m n p q r u v : Frac o} {α β μ ν ρ : ℝ}

lemma pure_factor (hu : u ≠ 0) (hv : v ≠ 0) (hz : Z u = 0) (hw : Z v = 0)
    (hq : q ≠ 0) (hk : Z q = 0) (h₀ : (u+v)^2-u^2 ≠ 0)
    (hb : Z (Z b) = v^2*b) (hm : Z m = q*Z b)
    (he : ((u+v)^2-u^2)*m = Z (Z m) + (2*u)*Z m) :
    Z b = v*b ∧ m = q*b := by
  rw [hm,Z_mul,hk,zero_mul,zero_add,hb] at he
  have hh := congrArg Z he
  simp only [Z_mul,Z_sub,Z_add,Z_sq,Z_two,hz,hw,hk,hb,hm] at hh
  have h₁ : Z b = v*b := by
    apply sub_eq_zero.mp
    have hn := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (2 : Frac o) ≠ 0) hu) hv) hq
    refine (mul_eq_zero.mp ?_).resolve_left hn
    linear_combination hh
  refine ⟨h₁,mul_left_cancel₀ h₀ ?_⟩
  rw [he,h₁]
  ring

lemma factors (hd : μ ≠ ν ∧ μ ≠ ρ ∧ ν ≠ ρ) (hα : α^2 = μ) (hβ : β^2 = ν)
    (hs : (α+β)^2 = ρ) : α ≠ 0 ∧ β ≠ 0 ∧ ρ ≠ 0 := by
  refine ⟨fun he => hd.2.2 (hβ.symm.trans (by simpa [he] using hs)),
    fun he => hd.2.1 (hα.symm.trans (by simpa [he] using hs)),?_⟩
  intro he
  rw [he] at hs
  have hn : α+β = 0 := sq_eq_zero_iff.mp hs
  apply hd.1
  rw [← hα,← hβ,show α = -β by linarith]
  ring

lemma Diagonal.pure (h : Diagonal a b m n 0 q 0 α β μ ν ρ)
    (hp : Profile a b c m n 0 q 0) (he : Oscillator a b c μ ν ρ)
    (hq : q ≠ 0) (hk : Z q = 0) :
    Z a = C o α*a ∧ Z b = C o β*b ∧ m = q*b ∧ n = q*a := by
  have hs := h.sum_sq hq
  obtain ⟨ha,hb,_⟩ := factors he.rates h.square₁ h.square₂ hs
  have hi := (C o).injective
  have hα : C o α ≠ 0 := (map_ne_zero_iff _ hi).mpr ha
  have hβ : C o β ≠ 0 := (map_ne_zero_iff _ hi).mpr hb
  have hm : Z m = q*Z b := by simpa only [zero_mul,zero_add,Z] using hp.dm (axis 2)
  have hn : Z n = q*Z a := by simpa only [zero_mul,add_zero,Z] using hp.dn (axis 2)
  have h₁ : (C o α+C o β)^2-(C o α)^2 = C o ρ-C o μ := by
    rw [← map_add,← map_pow,← map_pow,hs,h.square₁]
  have h₂ : (C o β+C o α)^2-(C o β)^2 = C o ρ-C o ν := by
    rw [add_comm,← map_add,← map_pow,← map_pow,hs,h.square₂]
  obtain ⟨hb',hm'⟩ := pure_factor hα hβ (Z_C _) (Z_C _) hq hk
    (by rw [h₁]; exact sub_ne_zero.mpr (hi.ne he.rates.2.1.symm))
    (by rw [← map_pow,h.square₂]; exact he.bEq) hm
    (by rw [h₁]; simpa only [mul_zero,zero_mul,add_zero] using h.first.left)
  obtain ⟨ha',hn'⟩ := pure_factor hβ hα (Z_C _) (Z_C _) hq hk
    (by rw [h₂]; exact sub_ne_zero.mpr (hi.ne he.rates.2.2.symm))
    (by rw [← map_pow,h.square₁]; exact he.aEq) hn
    (by rw [h₂]; simpa only [mul_zero,zero_mul,add_zero] using h.first.right)
  exact ⟨ha',hb',hm',hn'⟩

theorem Diagonal.product (h : Diagonal a b m n 0 q 0 α β μ ν ρ)
    (hp : Profile a b c m n 0 q 0) (he : Oscillator a b c μ ν ρ)
    (hq : q ≠ 0) (hk : Z q = 0) :
    Z a = C o α*a ∧ Z b = C o β*b ∧ c = q*a*b := by
  have hs := h.sum_sq hq
  obtain ⟨_,_,hρ⟩ := factors he.rates h.square₁ h.square₂ hs
  obtain ⟨ha,hb,hm,hn⟩ := h.pure hp he hq hk
  have hc : Z c = m*Z a+n*Z b := hp.dc _
  rw [ha,hb,hm,hn] at hc
  refine ⟨ha,hb,mul_left_cancel₀ ((map_ne_zero_iff (C o) (C o).injective).mpr hρ) ?_⟩
  rw [← he.cEq,hc,← hs,map_pow,map_add]
  simp only [Z_mul,Z_add,hk,Z_C,ha,hb]
  ring

end Heat.Helmholtz.Null
