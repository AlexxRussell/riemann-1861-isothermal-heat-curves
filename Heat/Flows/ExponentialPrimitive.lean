module

public import Heat.Flows.ExponentialProduct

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


namespace Proportion

open TranslationODE

namespace Equations
variable {P : Model K} {X Y Z a b c d f g x y z : K}
variable (h : Equations P)
include h

lemma shift (hy : Small P X y) (ct : P.T c = 0) (cd : P.δ c = 0) (cn : c ≠ 0) :
    ∃ g, Small P X g ∧ P.δ g+c*g = y := by
  let z := P.δ (P.δ y)/c
  let t := (P.δ y-z)/c
  let g := (y-t)/c
  have hz : P.δ z = 0 := by simp [z,Derivation.leibniz_div,hy.three,cd]
  have rule (u : K) : P.δ (u/c) = P.δ u/c := by
    simp [div_eq_mul_inv,Derivation.leibniz,Derivation.leibniz_inv,cd,mul_comm]
  have ht : P.δ t = z := by
    unfold t z
    rw [rule,map_sub,hz,sub_zero]
  have hg : P.δ g = t := by
    unfold g t
    rw [rule,map_sub,ht]
  refine ⟨g,⟨?_,by rw [hg,ht,hz],?_⟩,?_⟩
  · simp [g,t,z,Derivation.leibniz_div,ct,hy.base,h.tδ hy.base,h.tδ (h.tδ hy.base)]
  · intro he
    rw [hg,ht]
    simp [z,hy.flat he]
  rw [hg]
  unfold g
  rw [mul_div_cancel₀ _ cn]
  ring

end Equations

end Proportion
end Shear
end Moving
end Heat.Flows
