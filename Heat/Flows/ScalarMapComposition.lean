module

public import Heat.Flows.ScalarMapCartesian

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

def id (U : Space K) : Extension U U :=
  ⟨RingHom.id K, fun _ _ => rfl⟩

def comp {J : Type*} [Field J] {V : Space J} (N : Extension W V) (M : Extension U W) :
    Extension U V where
  i := N.i.comp M.i
  dir j x := by rw [RingHom.comp_apply,N.dir,M.dir,RingHom.comp_apply]

open Focal.Extension
variable [CharZero K] (U : Space K) (u : K) [Fact (¬ IsSquare u)]
local notation "F" => QuadraticAlgebra K u 0

def quadratic : Space F where
  dir j := Focal.Extension.lift (U.dir j)
  comm j k x := commute _ _ x (U.comm j k _) (U.comm j k _) (U.comm j k _)

def embed : Extension U (quadratic U u) :=
  ⟨algebraMap K F,fun j x => Focal.Extension.scalar (U.dir j) x⟩

lemma root : (⟨0,1⟩ : F)^2 = (embed U u).i u := by
  change (⟨0,1⟩ : F)^2 = algebraMap K F u
  rw [sq]
  apply QuadraticAlgebra.ext <;> simp

end Extension

end Shear
end Moving
end Heat.Flows
