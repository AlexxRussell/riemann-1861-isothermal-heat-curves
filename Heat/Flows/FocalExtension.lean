module

public import Heat.Flows.FocalPrincipal
public import Mathlib.Algebra.QuadraticAlgebra.Basic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

/-- The two summands in the logarithmic derivative of a square root. -/
def rate (L : Derivation ℤ K K) (u : K) := L u/(2*u)

lemma rate_comm (R D : Derivation ℤ K K) {u : K} (hc : R (D u) = D (R u)) :
    R (rate D u) = D (rate R u) := by
  simp only [rate,Derivation.leibniz_div,Derivation.leibniz,smul_eq_mul,d_two,hc]
  ring

namespace Extension
variable {u : K} [CharZero K] [Fact (¬ IsSquare u)]
open QuadraticAlgebra
local notation "F" => QuadraticAlgebra K u 0

omit [CharZero K] in
lemma nonzero : u ≠ 0 := by
  intro he
  exact (Fact.out : ¬ IsSquare u) ⟨0,by rw [he,mul_zero]⟩

def derive (L : Derivation ℤ K K) (z : F) : F := ⟨L z.re,L z.im + rate L u*z.im⟩

omit [CharZero K] [Fact (¬ IsSquare u)] in
lemma derive_add (L : Derivation ℤ K K) (x y : F) :
    derive L (x+y) = derive L x + derive L y := by
  apply QuadraticAlgebra.ext <;> simp [derive]
  ring

lemma derive_mul (L : Derivation ℤ K K) (x y : F) :
    derive L (x*y) = x*derive L y+y*derive L x := by
  have hu : L u = 2*u*rate L u := (mul_div_cancel₀ _ (mul_ne_zero two_ne_zero nonzero)).symm
  apply QuadraticAlgebra.ext
  · simp only [derive,re_mul,im_mul,re_add,Derivation.leibniz,map_add,smul_eq_mul]
    linear_combination x.im*y.im*hu
  · simp only [derive,re_mul,im_mul,im_add,Derivation.leibniz,map_add,map_zero,smul_eq_mul]
    ring

def lift (L : Derivation ℤ K K) : Derivation ℤ F F :=
  let b : F →+ F := {
    toFun := derive L
    map_zero' := by apply QuadraticAlgebra.ext <;> simp [derive]
    map_add' := derive_add L }
  Derivation.mk' b.toIntLinearMap (fun x y => derive_mul L x y)

lemma real (L : Derivation ℤ K K) (x : F) : (lift L x).re = L x.re := rfl

lemma imag (L : Derivation ℤ K K) (x : F) :
    (lift L x).im = L x.im + rate L u * x.im := rfl

lemma scalar (L : Derivation ℤ K K) (x : K) :
    lift L (algebraMap K F x) = algebraMap K F (L x) := by
  apply QuadraticAlgebra.ext
  · rfl
  · rw [imag,algebraMap_im,algebraMap_im,map_zero,mul_zero,zero_add]

end Extension

end Focal
end Heat.Flows
