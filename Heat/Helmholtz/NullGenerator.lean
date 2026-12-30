module

public import Heat.Helmholtz.NullFlat

@[expose] public section

/-! The vertical derivative acts on the two horizontal gradients by a matrix depending only on height. -/

noncomputable section
namespace Heat.Helmholtz.Null
open Flows Real Matrix Set Filter
open scoped Topology ContDiff Matrix


variable {o : Point} {a b c m n u P Q R S : Frac o} {μ ν ρ : ℝ}

structure Conformal (a u R S : Frac o) : Prop where
  vr : Vertical R
  vs : Vertical S
  dx : X u = R*X a+S*Y a
  dy : Y u = R*Y a-S*X a

structure Generated (a b u m n : Frac o) : Prop where
  vm : Vertical m
  vn : Vertical n
  dx : X u = m*X a+n*X b
  dy : Y u = m*Y a+n*Y b

lemma Vertical.two : Vertical (2 : Frac o) := ⟨X_two,Y_two⟩

lemma Ratio.conformal (h : Ratio a b P Q) (he : Oscillator a b c μ ν ρ) (hq : Q ≠ 0)
    (hv : Vertical P) (hw : Vertical Q) : ∃ R S, Conformal a (Z a) R S := by
  have hn : 2*((Z P)^2+(Z Q)^2) ≠ 0 :=
    mul_ne_zero (by norm_num) (sum_sq_ne (h.nonstationary he hq))
  have hd : Vertical (2*((Z P)^2+(Z Q)^2)) := by
    rw [pow_two,pow_two]
    exact Vertical.two.mul ((hv.z.mul hv.z).add (hw.z.mul hw.z))
  obtain ⟨hx,hy⟩ := h.slope he
  refine ⟨-(Z P*shift μ ν P + Z Q*shift μ ν Q)/(2*((Z P)^2+(Z Q)^2)),
    (Z Q*shift μ ν P - Z P*shift μ ν Q)/(2*((Z P)^2+(Z Q)^2)),
    (((hv.z.mul (hv.shifted μ ν)).add (hw.z.mul (hw.shifted μ ν))).neg.div hd),
    ((hw.z.mul (hv.shifted μ ν)).sub (hv.z.mul (hw.shifted μ ν))).div hd,?_,?_⟩
  · rw [← ZX]
    apply mul_left_cancel₀ hn
    rw [mul_add (2*((Z P)^2+(Z Q)^2)),← mul_assoc,← mul_assoc, mul_div_cancel₀ _ hn,mul_div_cancel₀ _ hn]
    linear_combination Z P*hx - Z Q*hy
  rw [← ZY]
  apply mul_left_cancel₀ hn
  rw [mul_sub,← mul_assoc,← mul_assoc,mul_div_cancel₀ _ hn,mul_div_cancel₀ _ hn]
  linear_combination Z Q*hx + Z P*hy

lemma Ratio.other (h : Ratio a b P Q) (hv : Vertical P) (hw : Vertical Q)
    (hu : Conformal a (Z a) R S) :
    Conformal a (Z b) (Z P+P*R-Q*S) (Z Q+P*S+Q*R) := by
  refine ⟨(hv.z.add (hv.mul hu.vr)).sub (hw.mul hu.vs),
    (hw.z.add (hv.mul hu.vs)).add (hw.mul hu.vr),?_,?_⟩
  · rw [← ZX,h.dx,Z_add,Z_mul,Z_mul,ZX,ZY,hu.dx,hu.dy]
    ring
  rw [← ZY,h.dy,Z_sub,Z_mul,Z_mul,ZX,ZY,hu.dx,hu.dy]
  ring

lemma Conformal.generate (h : Conformal a u R S) (hr : Ratio a b P Q)
    (hv : Vertical P) (hw : Vertical Q) (hq : Q ≠ 0) :
    Generated a b u (R-P*(S/Q)) (S/Q) := by
  have hk := h.vs.div hw
  refine ⟨h.vr.sub (hv.mul hk),hk,?_,?_⟩
  · rw [h.dx,hr.dx]
    field_simp
    ring
  rw [h.dy,hr.dy]
  field_simp
  ring

theorem Ratio.generate (h : Ratio a b P Q) (he : Oscillator a b c μ ν ρ) (hq : Q ≠ 0)
    (hv : Vertical P) (hw : Vertical Q) :
    ∃ u v s t, Generated a b (Z a) u v ∧ Generated a b (Z b) s t := by
  obtain ⟨R,S,hu⟩ := h.conformal he hq hv hw
  exact ⟨_,_,_,_,hu.generate h hv hw hq,(h.other hv hw hu).generate h hv hw hq⟩

end Heat.Helmholtz.Null
