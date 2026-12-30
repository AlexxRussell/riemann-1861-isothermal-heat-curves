module

public import Heat.Flows.ScalarMapDescent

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


variable {U : Space K} {T : Derivation ℤ K K} {v : Vec K}

lemma Fixed.scale (h : Fixed U T v) (hn : v ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ T c = 0 ∧ ∀ i j, U.dir i ((c • v) j) = 0 := by
  obtain ⟨r,hr⟩ := Function.ne_iff.mp hn
  change v r ≠ 0 at hr
  refine ⟨(v r)⁻¹,inv_ne_zero hr,by simp [Derivation.leibniz_inv,h.1],?_⟩
  intro i j
  rw [Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,Derivation.leibniz_div]
  simp only [smul_eq_mul,h.2 i r j,sub_self,mul_zero]

/-- A Cartesian translation with nonzero action on both labels,
preserving all functions constant on the original fibres. -/
def Symmetry (P : Patch K) : Prop :=
  ∃ v : Vec K, (∀ i j, P.P.dir i (v j) = 0) ∧ P.P.walk v P.r ≠ 0 ∧ P.P.walk v P.s ≠ 0 ∧
    ∀ x, P.T x = 0 → P.T (P.P.walk v x) = 0

end Shear
end Moving
end Heat.Flows
