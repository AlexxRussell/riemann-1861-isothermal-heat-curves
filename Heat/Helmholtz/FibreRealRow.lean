module

public import Heat.Helmholtz.FibreTop

@[expose] public section

/-! One nonzero differentiated relation blocks the entire complex amplitude, since real directions already span the plane. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
open Realize (Compatible ringAt)
open Ray (data data_succ readings keep_known)
variable {Ω : Type*} {I J : Type} {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {f g : Batch p} {n m : ℕ} {l : Fin 3}

open Ray (Records Rule Aux Plane Slab auxiliary prolong couple)
open Drive (core control speed Lift)
variable {K : Type} {L : Rule K} {a : K → Batch p} {r : Bool → Batch p}
  {y : K → ℝ} {c : Bool → germs 0} {Y : Aux K → germs 0} {o : Point}

open MvPolynomial (pderiv)
variable [Fintype J] {v : J → ℝ} {i : Fin 3} {α : Bool → ℝ}

open Conic (Direction Isotropic)
open Ray (Readout Picks Resolves Source Seen Sense unknown controls)
variable {q V : Direction} {R : Readout} {z : ℂ} {D : Source p}

lemma real_product (A : ℝ) (z : ℂ) : ((A:ℂ)*z).re = A*z.re := by
  rw [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]

lemma independent (hr : Picks R q V) {A B : ℝ}
    (h : (A:ℂ) * q R.along + (B:ℂ) * q R.side = 0) : A = 0 ∧ B = 0 := by
  have hi := hr.2.1
  let c := Complex.I / q R.along
  have hh : c*q R.along = Complex.I := div_mul_cancel₀ _ hi
  have hb : B = 0 := by
    have he : c * ((A:ℂ) * q R.along + (B:ℂ) * q R.side) =
        (A:ℂ) * Complex.I + (B:ℂ) * (c*q R.side) := by rw [←hh];ring
    rw [h,mul_zero] at he
    have hn := congrArg Complex.re he.symm
    simp only [Complex.add_re,real_product,Complex.I_re,Complex.zero_re,mul_zero,zero_add] at hn
    exact (mul_eq_zero.mp hn).resolve_right (fun hx =>
      div_ne_zero Complex.I_ne_zero hi (hr.2.2 c (by rw [hh];rfl) hx))
  rw [hb,Complex.ofReal_zero,zero_mul,add_zero] at h
  exact ⟨Complex.ofReal_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hi),hb⟩

def signal (R : Readout) (q : Direction) (z : ℂ) (i : Fin 3) (b : Bool) :=
  (z * q i * q (if b then R.side else R.along)).re

lemma stop (hq : Isotropic q) (hr : Picks R q V) {A B : ℝ}
    (h : ∀ i, A * signal R q z i false + B * signal R q z i true = 0) :
    z = 0 ∨ (A = 0 ∧ B = 0) := by
  have he : z * ((A:ℂ)*q R.along + (B:ℂ)*q R.side) = 0 := by
    apply Wave.pure_imaginary hq
    intro i
    rw [show z * ((A:ℂ)*q R.along + (B:ℂ)*q R.side) * q i =
      (A:ℂ) * (z * q i * q R.along) + (B:ℂ) * (z * q i * q R.side) by ring]
    rw [Complex.add_re,real_product,real_product]
    exact h i
  exact (mul_eq_zero.mp he).imp_right (independent hr)

end Fibre

end Heat.Helmholtz.Rational
