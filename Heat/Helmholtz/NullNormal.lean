module

public import Heat.Helmholtz.NullPurity

@[expose] public section

/-! Constant-line normal form in the field of spatial germs. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point} {a b c m n p q r P Q f g : Frac o} {α β γ μ ν ρ : ℝ}

structure Product (a b c Q : Frac o) (α β γ : ℝ) : Prop where
  cross : c = C o γ*a*b
  factor : γ ≠ 0
  left : Z a = C o α*a
  right : Z b = C o β*b
  ratio : Ratio a b 0 Q
  nonzero : Q ≠ 0
  vertical : Vertical Q

lemma Ratio.zero_real (h : Ratio a b P Q) (hh : hor a b = 0) : P = 0 := by
  refine (mul_eq_zero.mp ?_).resolve_left (sum_sq_ne h.nonzero)
  rw [hor,h.dx,h.dy] at hh
  linear_combination hh

theorem normal_form (hw : Wave a b c μ ν ρ) (hr : Three a b)
    (hp : Profile a b c m n p q r) (h : Ratio a b P Q)
    (ht : Trace a b p q r) (hn : NullRoot m n) (hd : Additional P Q) :
    ∃ α β γ : ℝ, α^2 = μ ∧ β^2 = ν ∧ (α+β)^2 = ρ ∧ Product a b c Q α β γ := by
  obtain ⟨h₁,h₂⟩ := h.vertical hp ht hn hd
  have hq := h.imag_ne h₁ hp ht hw hr
  have he := h.oscillator h₁ h₂ hq hp ht hw
  obtain ⟨x,y,z,rfl,rfl,rfl⟩ := h.constant_hessian hp ht he h₁ h₂ hq
  obtain ⟨α,β,hk⟩ := he.diagonalize h h₁ h₂ hq hp
  obtain ⟨hx,hy,hz,hh⟩ := hk.cross ht (h.jac_ne hq) hw.rates.1 hp.inv (Z_C _) (Z_C _) (Z_C _)
  rw [hx,hz] at hp hk
  obtain ⟨ha,hb,hc⟩ := hk.product hp he hy (Z_C _)
  have h₀ := h.zero_real hh
  rw [h₀] at h
  exact ⟨α,β,y,hk.square₁,hk.square₂,hk.sum_sq hy,
    hc,(map_ne_zero_iff _ (C o).injective).mp hy,ha,hb,h,hq,h₂⟩

lemma Product.slope (h : Product a b c Q α β γ) :
    Z Q = (C o β-C o α)*Q := by
  have hx : X b = Q*Y a := by simpa using h.ratio.dx
  have hy : Y b = -(Q*X a) := by simpa using h.ratio.dy
  have he := congrArg Z hx
  have hf := congrArg Z hy
  simp only [Z_mul,Z_neg,ZX,ZY,h.left,h.right,X_mul,Y_mul,X_C,Y_C] at he hf
  rw [hx] at he
  rw [hy] at hf
  apply sub_eq_zero.mp
  rcases h.ratio.nonzero with hn|hn <;> refine (mul_eq_zero.mp ?_).resolve_left hn
  · linear_combination hf
  linear_combination -he

theorem Product.normalize (h : Product a b c Q α β γ)
    (hf : f ≠ 0) (hg : g ≠ 0) (hv : Vertical f) (hw : Vertical g)
    (he : Z f = -(C o α*f)) (hi : Z g = -(C o β*g)) :
    ∃ d : ℝ, d ≠ 0 ∧ Z (f*a) = 0 ∧ Z (g*b) = 0 ∧
      X (g*b) = -(C o d*Y (f*a)) ∧ Y (g*b) = C o d*X (f*a) := by
  have hz : Z (-(g*Q)/f) = 0 := by
    have hk := congrArg Z (div_mul_cancel₀ (-(g*Q)) hf)
    rw [Z_mul,he,Z_neg,Z_mul,hi,h.slope] at hk
    have hh : Z (-(g*Q)/f)*f = 0 := by
      linear_combination hk + C o α*(div_mul_cancel₀ (-(g*Q)) hf)
    exact (mul_eq_zero.mp hh).resolve_right hf
  have hp := (hw.mul h.vertical).neg.div hv
  obtain ⟨d,hd⟩ := constant hp.1 hp.2 hz
  have h₀ := (div_eq_iff hf).mp hd
  have hn : d ≠ 0 := by
    intro hd
    apply neg_ne_zero.mpr (mul_ne_zero hg h.nonzero)
    rw [h₀,hd,map_zero,zero_mul]
  refine ⟨d,hn,?_,?_,?_,?_⟩
  · rw [Z_mul,he,h.left]; ring
  · rw [Z_mul,hi,h.right]; ring
  · rw [X_mul,hw.1,Y_mul,hv.2,h.ratio.dx]
    linear_combination -Y a*h₀
  rw [Y_mul,hw.2,X_mul,hv.1,h.ratio.dy]
  linear_combination X a*h₀

end Heat.Helmholtz.Null
