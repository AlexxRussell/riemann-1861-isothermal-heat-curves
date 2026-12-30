module

public import Heat.Flows.ExceptionalEvaluation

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
namespace Integral
variable {S : Frame K} {x r y z : K}

lemma zero : Integral S x r 0 := ⟨_,.zero⟩
lemma one : Integral S x r 1 := ⟨_,.one⟩
lemma var : Integral S x r x := ⟨_,.variable_x⟩
lemma const (hc : Coeff S y) : Integral S x r y := ⟨_,hc.val⟩

lemma add (h : Integral S x r y) (k : Integral S x r z) : Integral S x r (y+z) :=
  h.elim fun _ hy ↦ k.elim fun _ hz ↦ ⟨_,hy.add hz⟩

lemma sub (h : Integral S x r y) (k : Integral S x r z) : Integral S x r (y-z) :=
  h.elim fun _ hy ↦ k.elim fun _ hz ↦ ⟨_,hy.sub hz⟩

lemma mul (h : Integral S x r y) (k : Integral S x r z) : Integral S x r (y*z) :=
  h.elim fun _ hy ↦ k.elim fun _ hz ↦ ⟨_,hy.mul hz⟩

lemma pow (h : Integral S x r y) (n : ℕ) : Integral S x r (y^n) :=
  h.elim fun _ hy ↦ ⟨_,hy.pow n⟩

end Integral

end Exceptional
end Shear
end Moving
end Heat.Flows
