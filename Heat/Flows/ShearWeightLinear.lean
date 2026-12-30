module

public import Heat.Flows.ShearWeightChain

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
namespace Chain
variable {S : Frame K} {x : K} {P : Table K} {a b c d : Slice K}
  (h : Chain S x P a b c d)
include h

lemma either : a.b ≠ 0 ∨ b.b ≠ 0 := by
  by_cases hn : a.b = 0
  · right; intro he; exact h.rank (by rw [hn,he,mul_zero,mul_zero])
  · exact .inl hn

lemma cancel {f g : K} (ha : f*a.b = g*a.b) (hb : f*b.b = g*b.b) : f = g :=
  h.either.elim (fun hn => mul_right_cancel₀ hn ha) (fun hn => mul_right_cancel₀ hn hb)

lemma independent (he : D S a.b*b.b = D S b.b*a.b) :
    D S a.a*b.b ≠ D S b.a*a.b := by
  intro hi
  exact h.rank (by linear_combination hi+x*he)

lemma compare (he : D S a.b*b.b = D S b.b*a.b)
    {f g : K} (ha : f*D S a.a = g*a.b) (hb : f*D S b.a = g*b.b) :
    f = 0 ∧ g = 0 := by
  have hf : f = 0 := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (h.independent he))
    linear_combination b.b*ha-a.b*hb
  exact ⟨hf,h.cancel (by rw [←ha,hf,zero_mul,zero_mul]) (by rw [←hb,hf,zero_mul,zero_mul])⟩

lemma zero_drift (he : D S a.b*b.b = D S b.b*a.b) : P.d = 0 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr (h.independent he))
  have ha := h.ab.second
  have hb := h.bc.second
  unfold W at ha hb
  linear_combination -b.b*ha+a.b*hb-2*P.m*he

end Chain

end Exceptional
end Shear
end Moving
end Heat.Flows
