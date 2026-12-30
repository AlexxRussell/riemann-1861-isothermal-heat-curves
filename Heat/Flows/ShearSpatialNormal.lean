module

public import Heat.Flows.ShearTransferReal
public import Heat.Flows.UnitNormalChart
public import Heat.Flows.TranslationPlaneSnapshot

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Patch
variable {U : Patch K} [CharZero K] (h : U.Regular)
include h

lemma parallel_iff : U.Parallel ↔ U.frame.B = 0 := by
  refine ⟨fun a => a.B,fun he => ⟨h,?_⟩⟩
  change U.O*(U.D (U.H^2)/(2*U.O)) = 0 at he
  rw [d_sq] at he
  have hd := (div_eq_zero_iff.mp ((mul_eq_zero.mp he).resolve_left h.nzO)).resolve_right
    (mul_ne_zero two_ne_zero h.nzO)
  exact (mul_eq_zero.mp hd).resolve_left (mul_ne_zero two_ne_zero h.nzH)

lemma axial_gradient (he : U.frame.B = 0) :
    ∃ v : K, U.P.grad (U.P.speed U.r) = v • U.P.grad U.r := by
  have hp := (parallel_iff h).mpr he
  have hs : U.P.speed U.r = U.O⁻¹ := (inv_eq_of_mul_eq_one_right h.norm).symm
  have ht : U.T (U.P.speed U.r) = 0 := by simp [hs,Derivation.leibniz_inv,h.to']
  have hd : U.D (U.P.speed U.r) = 0 := by
    simp [hs,Derivation.leibniz_inv,O,hp.dh]
  rw [hp.gradient ht,hd,zero_smul,add_zero,unit,smul_smul]
  rw [show U.E.r = U.O • U.P.grad U.r from rfl,smul_smul]
  exact ⟨_,rfl⟩

end Patch

end Moving
end Heat.Flows
