module

public import Heat.Flows.UnitNormalFlat

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

open Focal

lemma Space.div_add (P : Space K) (u v : Vec K) :
    P.div (u+v) = P.div u + P.div v := by
  simp [Space.div,Finset.sum_add_distrib]

def Patch.unit (U : Patch K) : Vec K := U.H⁻¹ • U.E.r

namespace Patch
variable {U : Patch K} {x y : K} [CharZero K]

namespace Parallel
variable (h : U.Parallel)
include h

lemma walk (x : K) : U.P.walk U.unit x = h.frameBase.R x := by
  rw [h.normal,unit,R,Space.walk_apply,Space.walk_apply,smul_dotProduct,smul_eq_mul]
  ring

lemma divergence : U.P.div U.unit = h.surface.g := by
  rw [unit,Space.div_smul,h.divr,h.bzero]
  change U.H⁻¹*(U.f+U.A+2*(0*U.z))+U.R U.H⁻¹ = U.A/U.H
  rw [Derivation.leibniz_inv,smul_eq_mul,h.hf]
  ring

lemma gradient (hx : U.T x = 0) : U.P.grad x =
    h.frameBase.R x • U.unit + U.D x • U.P.grad U.s := by
  have hr : U.P.grad x ⬝ᵥ U.E.r = U.R x := by rw [dotProduct_comm,R,Space.walk_apply]
  have hd : U.P.grad x ⬝ᵥ U.E.d = U.D x := by rw [dotProduct_comm,D,Space.walk_apply]
  have ht : U.P.grad x ⬝ᵥ U.E.t = 0 := by
    rw [dotProduct_comm,← Space.walk_apply]
    exact hx
  rw [h.metric.reconstruct (U.P.grad x),hr,hd,ht,h.normal,unit,h.side,Triad.lin,
    smul_smul,smul_smul,zero_mul,zero_smul,add_zero,O]
  congr 2
  ring

omit [CharZero K] in
lemma transverse (x : K) : U.P.walk (U.P.grad U.s) x = U.z * U.D x := by
  rw [h.side,D,Space.walk_apply,Space.walk_apply,smul_dotProduct,smul_eq_mul]

end Parallel
end Patch

end Moving
end Heat.Flows
