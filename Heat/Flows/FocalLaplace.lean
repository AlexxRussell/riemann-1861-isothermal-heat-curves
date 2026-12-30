module

public import Heat.Flows.FocalCompatible

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}

variable {g q : K}

namespace Base

/-- A varying speed and a pair of affine Laplacian laws. -/
structure Laplace (P : Base K) (g q c z : K) (L : K → K) : Prop where
  tg : P.T g = 0
  tq : P.T q = 0
  tc : P.T c = 0
  varying : P.T z ≠ 0
  lap : ∀ f, P.T f = 0 → L f = P.evolution g q f + z * P.error f c

namespace Laplace
variable {L : K → K} (h : P.Laplace g q c z L)
include h

lemma constraint (hx : P.T x = 0) (hl : P.T (L x) = 0) :
    P.error x c = 0 ∧ L x = P.evolution g q x := by
  have hr := P.preserveR _ hx
  have hd := P.preserveD _ hx
  have hs : P.T (P.evolution g q x) = 0 := by
    simp [evolution,Derivation.leibniz,h.tg,h.tq,hr,hd,P.preserveR _ hr]
  have he : P.T (P.error x c) = 0 := by
    simp [error,Derivation.leibniz,h.tc,hd,P.preserveD _ hd]
  rw [h.lap x hx,map_add,hs,Derivation.leibniz,he,smul_zero,zero_add,
    zero_add,smul_eq_mul] at hl
  have hv := (mul_eq_zero.mp hl).resolve_right h.varying
  exact ⟨hv,by rw [h.lap _ hx,hv,mul_zero,add_zero]⟩

theorem mode (hx : P.T x = 0) (hl : P.T (L x) = 0) (hll : P.T (L (L x)) = 0) :
    P.Mode g q c x := by
  obtain ⟨he,hw⟩ := h.constraint hx hl
  exact ⟨hx,he,by rw [← hw];exact (h.constraint hl hll).1⟩

end Laplace
end Base

end Focal
end Heat.Flows
