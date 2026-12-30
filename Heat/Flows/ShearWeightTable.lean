module

public import Heat.Flows.ShearWeightProjection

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
namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

lemma coeffs {s t : Slice K} (hs : s.Fixed S) (ht : t.Fixed S)
    (hi : S.R (s.eval x)*S.D (t.eval x) ≠ S.R (t.eval x)*S.D (s.eval x)) :
    (D S s.a+x*D S s.b)*t.b ≠ (D S t.a+x*D S t.b)*s.b := by
  have hn := h.determinant hi
  rw [h.ey hs,h.ey ht,h.dy,h.dy,
    mul_div_cancel_left₀ _ h.nz,mul_div_cancel_left₀ _ h.nz] at hn
  intro he
  apply hn
  linear_combination he

lemma table {s t w : Slice K} (hs : s.Fixed S) (ht : t.Fixed S) (hw : w.Fixed S)
    (hy : Solution S x (s.eval x) (t.eval x)) (hz : Solution S x (t.eval x) (w.eval x))
    (hi : S.R (s.eval x)*S.D (t.eval x) ≠ S.R (t.eval x)*S.D (s.eval x)) :
    ∃ P : Table K, System S x P := by
  obtain ⟨l,m,n,o,pr⟩ := h.polynomial hy hz hi
  by_cases hn : s.b = 0
  · have hn' : t.b ≠ 0 := by
      intro he
      exact h.coeffs hs ht hi (by rw [hn,he,mul_zero,mul_zero])
    exact ⟨_,h.project pr ht hw hn' hz⟩
  · exact ⟨_,h.project pr hs ht hn hy⟩

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
