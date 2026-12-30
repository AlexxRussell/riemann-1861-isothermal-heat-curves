module

public import Heat.Flows.EulerFormIntegrate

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
lemma Bound.origin {S : Frame K} {x c y : K} {n : ℕ}
    (h : Bound S x n y) (hc : Coeff S c) : At S x 0 (c+x*y) c := by
  obtain ⟨a,_,ha⟩ := h.value Coeff.zero
  simpa only [zero_mul,add_zero] using EulerRoot.Value.cons hc.basic (.const hc.fixed) ha

namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

lemma remove_initial (k : Measured S x) {n : ℕ} (p : Bound S x (n+1) (u S x)) :
    ∃ y, Bound S x n y ∧ u S x = x*y := by
  obtain ⟨b,y,hb,hy,he⟩ := p.quotient Coeff.zero
  rw [sub_zero] at he
  have hv : At S x 0 (u S x) b := by rw [he]; exact hy.origin hb
  have H : Initial S x 0 b 0 :=
    ⟨h,k,.regular hv,hb.fixed,map_zero _⟩
  rw [H.eliminated,zero_add] at he
  exact ⟨_,hy,he⟩

lemma resonant (k : Measured S x) {b c y : K} (hb : Coeff S b) (ht : S.T c = 0)
    (hc : E S (E S c) = 0) (hy : Bound S x 3 y)
    (he : x*u S x = b+x*(c+x*y)) : u S x = x*y := by
  obtain ⟨_,_,hv⟩ := hy.value Coeff.zero
  have hs : At S x 0 (c+x*y) c := by
    simpa using EulerRoot.Value.cons ht (.next (.const hc)) hv
  have hs' : Lead S x 0 1 (u S x) b := by
    unfold Lead
    rw [sub_zero,pow_one,he]
    simpa using EulerRoot.Value.cons hb.basic (.const hb.fixed) hs
  have H : Initial S x 1 b 0 := ⟨h,k,hs',hb.fixed,map_zero _⟩
  rw [H.eliminated,zero_add] at he
  have hj := mul_left_cancel₀ h.nz he
  have H' : Initial S x 0 c (E S c) := ⟨h,k,.regular (hj.symm ▸ hs),rfl,hc⟩
  rwa [H'.eliminated,zero_add] at hj

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
