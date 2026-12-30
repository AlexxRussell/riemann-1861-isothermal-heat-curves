module

public import Heat.Flows.ExceptionalReduction
public import Heat.Flows.EulerRootReduce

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
abbrev At (S : Frame K) (x r y a : K) := EulerRoot.Value S.T (E S) x r y a
def Integral (S : Frame K) (x r y : K) := ∃ a, At S x r y a

lemma Coeff.val {S : Frame K} {a x r : K} (h : Coeff S a) : At S x r a a :=
  .constant h.basic h.fixed

namespace Hyp
variable {S : Frame K} {x : K} [CharZero K] (h : Hyp S x)
include h

lemma eval_line {y : K} (hy : Linear S y) (r : K) : Integral S x r y := by
  obtain ⟨a,b,ha,hb,he⟩ := h.line hy
  rw [he]
  exact ⟨_,.cons ha.basic (.const ha.fixed) hb.val⟩

lemma eval_E {y r : K} (hy : Integral S x r y) : Integral S x r (E S y) := by
  obtain ⟨_,k⟩ := hy
  have hx : At S x r (E S x) r := by rw [h.ex]; exact .variable_x
  exact k.derivative h.te (fun _ hc => hc.derivative) hx

lemma eval_D {y r : K} (hy : Integral S x r y) : Integral S x r (D S y) := by
  obtain ⟨_,k⟩ := hy
  have hx : At S x r (D S x) 0 := by rw [h.dx]; exact .zero
  exact k.derivative h.td (fun {c} ht hc => EulerRoot.Value.closed c ht hc h.te h.commute) hx

lemma at_zero {r y a : K} (k : At S x r y a) (hy : y = 0) :
    a = 0 := k.vanish h.ex h.nz hy

end Hyp

end Exceptional
end Shear
end Moving
end Heat.Flows
