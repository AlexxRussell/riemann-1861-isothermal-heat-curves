module

public import Heat.Flows.AdaptedMixed

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal

variable {E : Triad K} {O z H J y : K}
  {X Y : Derivation ℤ K K} {a b c d f g : K}

variable [CharZero K]

lemma rotation_rate (m : Metric E O z) (h : Mixed E X a b c) (y : K) :
    act X (E.d+y • E.t) ⬝ᵥ (E.t+(-y) • E.d) =
    c*(1+y^2)+X y*z⁻¹ := by
  have ht : act X E.t ⬝ᵥ E.t = act X E.d ⬝ᵥ E.d := by
    apply mul_left_cancel₀ (two_ne_zero : (2:K) ≠ 0)
    rw [same,same,m.tt,m.dd]
  rw [act_add,act_smul]
  simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    skew X m.td,h.dt,ht,m.tt,m.td]
  ring

lemma Mixed.scaled (m : Scaled E O z H J y) (h : Mixed E X a b c) :
    Angles (tiltFrame E H J y) X ((a+y*b)/(H*J)) ((b-y*a)/(H*J))
      ((c*(1+y^2)+X y*z⁻¹)/J^2) := by
  have hd := m.metric
  constructor
  · simp only [tiltFrame,act_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,h.rd,h.rt,hd.rd,hd.rt,div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  · simp only [tiltFrame,act_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
      dotProduct_smul,smul_eq_mul,h.rd,h.rt,hd.rd,hd.rt,div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  · have hz : (E.d+y • E.t) ⬝ᵥ (E.t+(-y) • E.d) = 0 := by
      simp only [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,smul_eq_mul,
        hd.dd,hd.dt,hd.td,hd.tt]
      ring
    change act X (J⁻¹ • (E.d + y • E.t)) ⬝ᵥ (J⁻¹ • (E.t+(-y) • E.d)) = _
    rw [act_smul,dotProduct_smul,add_dotProduct,smul_dotProduct,smul_dotProduct,hz,
      rotation_rate hd h,smul_zero,zero_add,smul_eq_mul,smul_eq_mul,div_eq_mul_inv,← inv_pow]
    ring

end Shear
end Moving
end Heat.Flows
