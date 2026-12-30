module

public import Heat.Helmholtz.NullReal

@[expose] public section

/-! Horizontal harmonicity and the vertical oscillator equations. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point} {a b c m n p q r P Q : Frac o} {μ ν ρ : ℝ}

lemma Ratio.harmonic (h : Ratio a b P Q) (hv : Vertical P) (hw : Vertical Q) (hq : Q ≠ 0) :
    X (X a)+Y (Y a) = 0 ∧ X (X b)+Y (Y b) = 0 := by
  have h₀ := YX b
  rw [h.dx,h.dy] at h₀
  simp only [Y_add,Y_mul,X_sub,X_mul,hv.1,hv.2,hw.1,hw.2,YX] at h₀
  have ha : X (X a) + Y (Y a) = 0 := by
    apply (mul_eq_zero.mp (show Q*(X (X a)+Y (Y a)) = 0 by linear_combination h₀)).resolve_left hq
  refine ⟨ha,?_⟩
  rw [h.dx,h.dy]
  simp only [Y_sub,Y_mul,X_add,X_mul,hv.1,hv.2,hw.1,hw.2,YX]
  linear_combination P*ha

structure Oscillator (a b c : Frac o) (μ ν ρ : ℝ) : Prop where
  aEq : Z (Z a) = C o μ * a
  bEq : Z (Z b) = C o ν * b
  cEq : Z (Z c) = C o ρ * c
  rates : μ ≠ ν ∧ μ ≠ ρ ∧ ν ≠ ρ

lemma Ratio.oscillator (h : Ratio a b P Q) (hv : Vertical P) (hw : Vertical Q) (hq : Q ≠ 0)
    (hp : Profile a b c m n p q r) (ht : Trace a b p q r) (he : Wave a b c μ ν ρ) :
    Oscillator a b c μ ν ρ := by
  obtain ⟨hx,hy⟩ := h.harmonic hv hw hq
  refine ⟨by simpa only [lap,hx,zero_add] using he.aEq,by simpa only [lap,hy,zero_add] using he.bEq,?_,he.rates⟩
  have hc : X (X c) + Y (Y c) = 0 := by
    unfold X Y
    rw [hp.second,hp.second]
    unfold Trace X Y at ht
    unfold X Y at hx hy
    linear_combination m*hx+n*hy+ht
  simpa only [lap,hc,zero_add] using he.cEq

lemma ZZX (h : Z (Z a) = C o μ * a) : Z (Z (X a)) = C o μ * X a := by
  rw [ZX,ZX,h,X_mul,X_C,zero_mul,zero_add]

lemma ZZY (h : Z (Z a) = C o μ * a) : Z (Z (Y a)) = C o μ * Y a := by
  rw [ZY,ZY,h,Y_mul,Y_C,zero_mul,zero_add]

def shift (μ ν : ℝ) (f : Frac o) := Z (Z f) + (C o μ - C o ν)*f

lemma Vertical.shifted (hv : Vertical P) (μ ν : ℝ) : Vertical (shift μ ν P) :=
  hv.z.z.add (((Vertical.c μ).sub (Vertical.c ν)).mul hv)

lemma Ratio.slope (h : Ratio a b P Q) (he : Oscillator a b c μ ν ρ) :
    2*Z P*Z (X a) + 2*Z Q*Z (Y a) + shift μ ν P * X a + shift μ ν Q * Y a = 0 ∧
    2*Z P*Z (Y a) - 2*Z Q*Z (X a) + shift μ ν P * Y a - shift μ ν Q * X a = 0 := by
  have hx := ZZX he.bEq
  have hy := ZZY he.bEq
  rw [h.dx] at hx
  rw [h.dy] at hy
  simp only [Z_add,Z_mul,Z_sub,ZZX he.aEq,ZZY he.aEq] at hx hy
  unfold shift
  exact ⟨by linear_combination hx,by linear_combination hy⟩

lemma Ratio.nonstationary (h : Ratio a b P Q) (he : Oscillator a b c μ ν ρ) (hq : Q ≠ 0) :
    Z P ≠ 0 ∨ Z Q ≠ 0 := by
  by_contra! hz
  obtain ⟨hx,hy⟩ := h.slope he
  simp only [hz.1,hz.2,Z_zero,shift] at hx hy
  have hu : (C o μ-C o ν)*P = 0 ∧ -((C o μ-C o ν)*Q) = 0 := by
    apply cancel_pair h.nonzero
    · linear_combination hx
    linear_combination hy
  have hm := sub_ne_zero.mpr ((C o).injective.ne he.rates.1)
  exact neg_ne_zero.mpr (mul_ne_zero hm hq) hu.2

end Heat.Helmholtz.Null
