module

public import Heat.Flows.AdaptedDirection
public import Heat.Flows.MovingDrift
public import Heat.Flows.FocalCommute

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

/-- A change of coefficient field that intertwines every Cartesian
derivative. In particular no new independent variable is introduced. -/
structure Extension (U : Space K) (W : Space L) where
  i : K →+* L
  dir : ∀ j x, W.dir j (i x) = i (U.dir j x)

namespace Extension

variable (M : Extension U W)

lemma injective : Function.Injective M.i := M.i.injective

lemma nz {x : K} (h : x ≠ 0) : M.i x ≠ 0 := by
  intro he
  exact h (M.injective (he.trans (map_zero M.i).symm))

def push (v : Vec K) : Vec L := fun j => M.i (v j)

lemma grad (x : K) : W.grad (M.i x) = M.push (U.grad x) :=
  funext fun j => M.dir j x

lemma lap (x : K) : W.lap (M.i x) = M.i (U.lap x) := by
  simp only [Space.lap,Space.div,Space.grad,M.dir,map_sum]

lemma dot (v w : Vec K) : M.push v ⬝ᵥ M.push w = M.i (v ⬝ᵥ w) := by
  simp only [dotProduct,push,map_sum,map_mul]

lemma walk (v : Vec K) (x : K) : W.walk (M.push v) (M.i x) = M.i (U.walk v x) := by
  rw [W.walk_apply,M.grad,M.dot,U.walk_apply]

lemma action (v w : Vec K) : act (W.walk (M.push v)) (M.push w) =
    M.push (act (U.walk v) w) := funext fun j => M.walk v (w j)

end Extension

end Shear
end Moving
end Heat.Flows
