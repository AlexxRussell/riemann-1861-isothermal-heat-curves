module

public import Heat.Flows.ScalarMapComposition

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


universe w

namespace Extension

variable {k : Type w} [Field k] [CharZero k] {U : Space k}

lemma adjoin (U : Space k) (u : k) :
    ∃ (L : Type w) (_ : Field L) (_ : CharZero L) (W : Space L)
      (M : Extension U W) (r : L), r^2 = M.i u := by
  by_cases hu : IsSquare u
  · obtain ⟨r,he⟩ := hu
    exact ⟨k,inferInstance,inferInstance,U,id U,r,by rw [sq]; exact he.symm⟩
  let _ : Fact (¬ IsSquare u) := ⟨hu⟩
  exact ⟨QuadraticAlgebra k u 0,inferInstance,inferInstance,quadratic U u,embed U u,⟨0,1⟩,root U u⟩

lemma two_roots (U : Space k) (u v : k) :
    ∃ (L : Type w) (_ : Field L) (_ : CharZero L) (W : Space L)
      (M : Extension U W) (r s : L), r^2 = M.i u ∧ s^2 = M.i v := by
  obtain ⟨L,hL,zL,W,M,r,hr⟩ := adjoin U u
  obtain ⟨J,hJ,zJ,V,N,s,hs⟩ := adjoin W (M.i v)
  exact ⟨J,hJ,zJ,V,N.comp M,N.i r,s,by rw [← map_pow,hr]; rfl,hs⟩

end Extension

end Shear
end Moving
end Heat.Flows
