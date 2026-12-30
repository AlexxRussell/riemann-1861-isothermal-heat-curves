module

public import Heat.Helmholtz.NullMatrix

@[expose] public section

/-! The two vertical exponents of a non-real slope are constant and their squares are the spatial eigenvalues. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point} {a b c m n u v s t p q r : Frac o} {μ ν ρ : ℝ}
local notation "H₀" => hess p q r
local notation "Λ" => rates (C o μ) (C o ν)
local notation "C₀" => target (C o μ) (C o ν) (C o ρ) p q r
local notation "D₀" => defect (C o μ) (C o ν) (C o ρ) p q r

theorem matrix_rigidity {K : Mat (Frac o)} (hd : μ ≠ ν ∧ μ ≠ ρ ∧ ν ≠ ρ)
    (hh : p*r-q^2 ≠ 0) (hp : Z p = 0) (hq : Z q = 0) (hr : Z r = 0)
    (hk : δ K = Λ-K*K) (he : K*H₀*Kᵀ = C₀) : K*K = Λ := by
  have hv : (Λ-K*K)*H₀*Kᵀ + K*H₀*(Λ-K*K)ᵀ = 0 := by
    have hv := congrArg δ he
    rw [δ_target μ ν ρ hp hq hr,δ_mul,δ_mul,δ_transpose,hk,δ_hess hp hq hr,
      Matrix.mul_zero,add_zero] at hv
    exact hv
  have hs : Skew (D₀*Kᵀ) := skew_of_deriv (hess_symm ..) (hess_symm ..) he hv
  have ht := δ_skew hs
  rw [δ_mul,δ_defect μ ν ρ hp hq hr,Matrix.zero_mul,zero_add,δ_transpose,hk] at ht
  have hi := (C o).injective
  exact square_eq (hi.ne hd.1) (hi.ne hd.2.1) (hi.ne hd.2.2) (by rwa [det_hess]) he hv ht

theorem Coeffs.exponents (h : Coeffs u v s t p q r μ ν ρ) (hi : Riccati u v s t μ ν)
    (hd : μ ≠ ν ∧ μ ≠ ρ ∧ ν ≠ ρ) (hh : p*r-q^2 ≠ 0)
    (hp : Z p = 0) (hq : Z q = 0) (hr : Z r = 0)
    (hu : Vertical u) (ht : Vertical t) :
    ∃ α β : ℝ, u = C o α ∧ v = 0 ∧ s = 0 ∧ t = C o β ∧ α^2 = μ ∧ β^2 = ν := by
  have hk := matrix_rigidity hd hh hp hq hr hi.matrix h.matrix
  obtain ⟨h₀,h₁,h₂⟩ := diagonal ((C o).injective.ne hd.1) hk
  have hv : v = 0 := entry h₀ 1 0
  have hs : s = 0 := entry h₀ 0 1
  have hz := hi.matrix
  rw [hk,sub_self] at hz
  obtain ⟨α,hα⟩ := constant hu.1 hu.2 (show Z u = 0 from entry hz 0 0)
  obtain ⟨β,hβ⟩ := constant ht.1 ht.2 (show Z t = 0 from entry hz 1 1)
  refine ⟨α,β,hα,hv,hs,hβ,(C o).injective ?_,(C o).injective ?_⟩
  · rw [map_pow,← hα]
    exact h₁
  rw [map_pow,← hβ]
  exact h₂

structure Diagonal (a b m n p q r : Frac o) (α β μ ν ρ : ℝ) : Prop where
  left : Generated a b (Z a) (C o α) 0
  right : Generated a b (Z b) 0 (C o β)
  first : Force m n (C o α) 0 0 (C o β) μ ν ρ
  second : Coeffs (C o α) 0 0 (C o β) p q r μ ν ρ
  square₁ : α^2 = μ
  square₂ : β^2 = ν

theorem Oscillator.diagonalize {P Q : Frac o} {x y z : ℝ}
    (he : Oscillator a b c μ ν ρ) (h : Ratio a b P Q) (hv : Vertical P)
    (hw : Vertical Q) (hq : Q ≠ 0)
    (hp : Profile a b c m n (C o x) (C o y) (C o z)) :
    ∃ α β, Diagonal a b m n (C o x) (C o y) (C o z) α β μ ν ρ := by
  obtain ⟨u,v,s,t,ha,hb⟩ := h.generate he hq hv hw
  have hj := h.jac_ne hq
  have h₁ := he.force hp ha hb hj
  have h₂ := h₁.coeffs he hp ha hb hj (Vertical.c _) (Vertical.c _) (Vertical.c _)
  obtain ⟨α,β,rfl,rfl,rfl,rfl,hα,hβ⟩ := h₂.exponents (he.riccati ha hb hj) he.rates hp.inv
    (Z_C _) (Z_C _) (Z_C _) ha.vm hb.vn
  exact ⟨α,β,ha,hb,h₁,h₂,hα,hβ⟩

end Heat.Helmholtz.Null
