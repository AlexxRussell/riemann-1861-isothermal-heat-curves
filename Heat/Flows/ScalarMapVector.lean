module

public import Heat.Flows.ScalarMapRoots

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


variable {L : Type*} [Field L] {U : Space K} {W : Space L}

namespace Extension
variable (M : Extension U W)

lemma add (x y : Vec K) : M.push (x+y) = M.push x+M.push y := by
  funext i
  simp [push]

lemma smul (a : K) (x : Vec K) : M.push (a • x) = M.i a • M.push x := by
  funext i
  simp [push]

lemma cross (x y : Vec K) : M.push x ⨯₃ M.push y = M.push (x ⨯₃ y) := by
  funext i
  fin_cases i <;> simp [cross_apply,push]

lemma speed (x : K) : W.speed (M.i x) = M.i (U.speed x) := by
  rw [Space.speed,M.grad,M.dot,Space.speed]

lemma fibre (x y z : K) : W.fibre (M.i x) (M.i y) (M.i z) = M.i (U.fibre x y z) := by
  rw [Space.fibre,M.grad,M.grad,M.grad,M.cross,M.dot,Space.fibre]

end Extension

end Shear
end Moving
end Heat.Flows
