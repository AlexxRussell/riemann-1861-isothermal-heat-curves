module

public import Heat.Flows.UnitNormalMean

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

open Focal

namespace Patch
variable {U : Patch K} [CharZero K]

lemma radial_speed (h : U.Regular)
    (hg : U.P.grad U.s ⬝ᵥ U.P.grad (U.P.speed U.r) = 0) : U.Parallel := by
  have hd : U.D (U.P.speed U.r) = 0 := by
    change U.P.walk (U.z⁻¹ • U.P.grad U.s) (U.P.speed U.r) = _
    rw [Space.walk_apply,smul_dotProduct,hg,smul_zero]
  have he := congrArg U.D h.norm
  rw [Derivation.leibniz,hd,smul_zero,zero_add,smul_eq_mul,Derivation.map_one_eq_zero] at he
  have hn : U.P.speed U.r ≠ 0 := by
    intro hz
    exact one_ne_zero (h.norm.symm.trans (by rw [hz,mul_zero]))
  have hh := (mul_eq_zero.mp he).resolve_left hn
  rw [O,d_sq] at hh
  exact ⟨h,(mul_eq_zero.mp hh).resolve_left (mul_ne_zero two_ne_zero h.nzH)⟩

end Patch

namespace Space

def Stable (P : Space K) (r s f : K) :=
  P.fibre r s f = 0 ∧ P.fibre r s (P.lap f) = 0 ∧ P.fibre r s (P.lap (P.lap f)) = 0

def determinant (P : Space K) (r s f g : K) :=
  (P.grad r ⬝ᵥ P.grad f)*(P.grad s ⬝ᵥ P.grad g)-
  (P.grad r ⬝ᵥ P.grad g)*(P.grad s ⬝ᵥ P.grad f)

variable {U : Patch K} {x y : K}

lemma mode (hx : U.P.Stable U.r U.s x) : Patch.Parallel.basicMode U x := by
  unfold Patch.Parallel.basicMode
  simp only [Patch.tangent,hx.1,hx.2.1,hx.2.2,mul_zero,and_self]

lemma jac (h : U.Regular) (hj : U.P.determinant U.r U.s x y ≠ 0) :
    U.R x*U.D y-U.R y*U.D x ≠ 0 := by
  have he : U.R x*U.D y-U.R y*U.D x =
      U.O*U.z⁻¹*U.P.determinant U.r U.s x y := by
    simp only [Patch.R,Patch.D,Patch.E,walk_apply,smul_dotProduct,smul_eq_mul,determinant]
    ring
  rw [he]
  exact mul_ne_zero (mul_ne_zero h.nzO (inv_ne_zero h.nz)) hj

end Space

end Moving
end Heat.Flows
