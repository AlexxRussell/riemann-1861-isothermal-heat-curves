module

public import Heat.Flows.EulerFormConstants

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
namespace Expansion
variable {S : Frame K} {x a b A B c d f g i : K} [CharZero K]
  (H : Expansion S x a b A B c d f g i)
include H

omit [CharZero K] in
lemma eval {r : K} :
    At S x r ((a+x*b)^2*u S x) (A+B*r+c*r^2+d*r^3+f*r^4+g*r^5+i*r^6) := by
  rw [H.form]
  have hx : At S x r x r := .variable_x
  have hc : At S x r c c := .scalar H.tc (.next (.const H.dc))
  exact (((((H.cA.val.add (H.cB.val.mul hx)).add (hc.mul (hx.pow 2))).add
    (H.cd.val.mul (hx.pow 3))).add (H.cf.val.mul (hx.pow 4))).add
      (H.cg.val.mul (hx.pow 5))).add (H.ci.val.mul (hx.pow 6))

omit [CharZero K] in
lemma degree (he : E S c = 0) : Bound S x 6 ((a+x*b)^2*u S x) := by
  rw [H.form]
  convert Bound.more H.cA (.more H.cB (.more ⟨H.tc,he⟩ (.more H.cd
    (.more H.cf (.more H.cg (.base H.ci)))))) using 1
  ring

end Expansion

end Exceptional
end Shear
end Moving
end Heat.Flows
