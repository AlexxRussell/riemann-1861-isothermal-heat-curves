module

public import Heat.Flows.PrincipalLeaf

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

namespace Principal

variable [CharZero K]

namespace Adapted
variable {A : Leaf K} (h : Adapted A)
include h

lemma bracket (x : K) : A.R (A.D x)-A.D (A.R x) =
    -A.a*A.R x+(-A.b)*A.D x+0*A.N x := by
  have hi : act A.R A.E.d-act A.D A.E.r = A.E.lin (-A.a) (-A.b) 0 := by
    rw [h.r.d h.metric,h.d.r h.metric,Triad.lin]
    module
  exact Developable.bracket A.U A.E _ _ _ _ rfl rfl hi x

lemma gauss : A.R A.b-A.D A.a =
    -A.a^2-A.b^2+(A.j^2-A.g*A.k)*A.y^2 := by
  have m := h.metric
  have he := spin A.R A.D A.R A.D A.N _ _ _ h.bracket A.E.r A.E.d
  rw [h.r.rd,h.d.rd,zero_mul,add_zero,h.d.r m,h.r.d m,h.r.r m,h.d.d m] at he
  simp [add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    m.dr,m.dt,m.tr,m.tt] at he
  linear_combination he

lemma rank_one : A.j^2 = A.g*A.k := by
  have he := congrArg A.fibre h.gauss
  simp only [map_add,map_sub,map_neg,Derivation.leibniz,smul_eq_mul,d_sq,h.a',h.b',h.j',h.g',
    h.k',h.stableR _ h.b',h.stableD _ h.a'] at he
  apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero h.y) h.varying)
  linear_combination -he

end Adapted

end Principal
end Developable
end Moving
end Heat.Flows
