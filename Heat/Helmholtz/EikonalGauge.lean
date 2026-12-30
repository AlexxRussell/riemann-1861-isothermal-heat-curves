module

public import Heat.Helmholtz.EikonalBochner

@[expose] public section

/-! The characteristic direction has a canonical unit multiple up to sign, supplied by the phase of the null tangent. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

variable {Y₀ : V p}

def field (X : Model p) (z f : Q p) := f • nv X z

structure Gauge (X : Model p) (z f : Q p) : Prop extends Resonant X z where
  exactness : defect X z = 0
  normed : f^2*rad X z = 1

lemma gauge (hs : System M X) (h : ExactField X) : ∃ z f, Gauge X z f := by
  obtain ⟨z,hz,hk⟩ := h
  obtain ⟨q,hq⟩ := (hz.phase_unit hs).exists_left_inv
  refine ⟨z,imag p*q,hz,hk,?_⟩
  rw [mul_pow,imag_sq]
  have hh : (q*phase X z)^2 = 1 := by rw [hq,one_pow]
  rw [mul_pow,hz.phase_sq] at hh
  linear_combination hh

lemma Gauge.unit (h : Gauge X z f) : IsUnit f := by
  have hh : IsUnit (f*(f*rad X z)) := by
    rw [← mul_assoc,← sq,h.normed]
    exact isUnit_one
  exact isUnit_of_mul_isUnit_left hh

lemma Gauge.speed (h : Gauge X z f) (hs : System M X) : field X z f ⬝ᵥ field X z f = 1 := by
  rw [field,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,h.width hs,
    ← mul_assoc,← sq,h.normed]

lemma Gauge.diff (h : Gauge X z f) (i : Fin 3) :
    2*G f i + f^3 * G (rad X z) i = 0 := by
  have hh := congrArg (fun u => G u i) h.normed
  simp only [sq,G_mul,G_one,Pi.add_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul] at hh
  linear_combination f * hh - 2*G f i*h.normed

lemma Gauge.grad_norm (h : Gauge X z f) (hs : System M X) :
    ∃ m : Q p, 2*m = -f^3*widthA X z ∧
      G f = m • nv X z + (f*slope X z) • gb X := by
  obtain ⟨q,hq⟩ := (two p).exists_right_inv
  let m := q*(-f^3*widthA X z)
  have hm : 2*m = -f^3*widthA X z := by rw [show m = _ from rfl,← mul_assoc,hq,one_mul]
  refine ⟨m,hm,?_⟩
  funext i
  have hh := h.diff i
  rw [h.rad_grad hs,h.widthB_eq hs,h.exactness,add_zero] at hh
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢
  apply (two p).mul_left_cancel
  linear_combination hh - nv X z i * hm + 2*f*slope X z*gb X i*h.normed

end Heat.Helmholtz.Elliptic
