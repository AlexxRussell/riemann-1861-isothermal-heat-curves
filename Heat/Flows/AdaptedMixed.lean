module

public import Heat.Flows.AdaptedTriad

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

/-- Unnormalized scalar products with the second and third axes. -/
structure Mixed (E : Triad K) (X : Derivation ℤ K K) (a b c : K) : Prop where
  rd : act X E.r ⬝ᵥ E.d = a
  rt : act X E.r ⬝ᵥ E.t = b
  dt : act X E.d ⬝ᵥ E.t = c

lemma Mixed.sum (h : Mixed E X a b c) (k : Mixed E Y d f g) (y : K) :
    Mixed E (X+y • Y) (a+y*d) (b+y*f) (c+y*g) := by
  constructor <;> simp only [act_sum,act_scale,add_dotProduct,smul_dotProduct,smul_eq_mul,
    h.rd,k.rd,h.rt,k.rt,h.dt,k.dt]

variable {S : Frame K} (h : Connection E S)
include h

lemma radial_mixed : Mixed E S.R (-S.B) 0 (-S.β*S.z⁻¹) := by
  have m := h.m
  constructor
  · simp [h.rr,Triad.lin,smul_dotProduct,add_dotProduct,m.rd,m.dd,m.nz]
  · simp [h.rr,Triad.lin,smul_dotProduct,add_dotProduct,m.rt,m.dt]
  · simp [h.rd,Triad.lin,smul_dotProduct,add_dotProduct,m.rt,m.dt,m.tt]

lemma side_mixed : Mixed E S.D (S.α*S.z⁻¹) (S.β*S.z⁻¹) (S.V*S.z⁻¹) := by
  have m := h.m
  constructor
  · simp [h.dr,Triad.lin,smul_dotProduct,add_dotProduct,m.rd,m.dd,m.td]
  · simp [h.dr,Triad.lin,smul_dotProduct,add_dotProduct,m.rt,m.dt,m.tt]
  · simp [h.dd,Triad.lin,smul_dotProduct,add_dotProduct,m.rt,m.dt,m.tt]

lemma tangent_mixed : Mixed E S.T (S.β*S.z⁻¹) (S.γ*S.z⁻¹) ((S.F-S.Y)*S.z⁻¹) := by
  have m := h.m
  constructor
  · simp [h.tr,Triad.lin,smul_dotProduct,add_dotProduct,m.dd,m.td]
  · simp [h.tr,Triad.lin,smul_dotProduct,add_dotProduct,m.dt,m.tt]
  · simp [h.td,Triad.lin,smul_dotProduct,add_dotProduct,m.rt,m.dt,m.tt]

end Shear
end Moving
end Heat.Flows
