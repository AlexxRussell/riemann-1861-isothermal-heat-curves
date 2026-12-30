module

public import Heat.Flows.MinimalLevelSpectrum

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


namespace Exceptional
namespace System
variable {S : Frame K} {x : K} {P : Table K} [CharZero K] (h : System S x P)
include h

lemma bound : Bound S x 8 (G S x) := by
  rw [h.curvature_sum,Table.gsum]
  convert Bound.more Coeff.zero (.more Coeff.zero (.more h.cg₂ (.more h.cg₃
    (.more h.cg₄ (.more h.cg₅ (.more h.cg₆ (.more h.cg₇ (.base h.cg₈)))))))) using 1
  ring

lemma spectral (he : E S (G S x) = 11*G S x) : G S x = 0 := by
  apply Bound.spectrum h.toHyp h.bound (k := 11) (by decide)
  simpa only [Nat.cast_ofNat] using he

lemma zero_eta (hd : P.d = 0) (hn : P.n = 0) : S.R S.h = S.h*S.A := by
  have hi := h.drift
  rw [hd,hn,add_zero,p] at hi
  have he := (mul_eq_zero.mp hi.symm).resolve_left h.toHyp.nz
  rw [h.toHyp.rate,sub_eq_zero.mp he]

end System

end Exceptional
end Shear
end Moving
end Heat.Flows
