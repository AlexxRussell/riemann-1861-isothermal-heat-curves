module

public import Heat.Flows.ProportionForces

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
variable {U : Space K} {E : Triad K} {S : Frame K}

lemma gradient (r : Coordinates U E S) {x : K} (hx : S.T x = 0) :
    U.grad x = (S.R x/S.O) • E.r+(S.D x*S.z) • E.d := by
  have hi : U.grad x = E.lin (S.R x/S.O) (S.D x*S.z) 0 := by
    apply r.m.coeff
    · rw [dotProduct_comm,← U.walk_apply,r.R,div_mul_cancel₀ _ r.m.nzO]
    · rw [dotProduct_comm,← U.walk_apply,r.D,mul_div_cancel_right₀ _ r.m.nz]
    · rw [dotProduct_comm,← U.walk_apply,r.T,hx,zero_div]
  simpa [Triad.lin] using hi

lemma plus (U : Space K) (a b : Vec K) : U.div (a+b) = U.div a+U.div b := by
  simp [Space.div,Finset.sum_add_distrib]

lemma quotient (r : Coordinates U E S) (k : Scales U E S) {x : K}
    (hx : S.T x = 0) (hw : S.w = 0) :
    U.lap x = (S.R (S.R x)+(S.A-S.f)*S.R x)/S.O+S.P*S.D x+
      S.z*(S.D (S.D x)+(S.Q+S.h)*S.D x) := by
  rw [Space.lap,gradient r hx,plus,U.div_smul,U.div_smul,r.R,r.D,k.divr,k.divd,
    Derivation.leibniz_div,Derivation.leibniz,smul_eq_mul,smul_eq_mul,k.ro,k.dz,hw,Frame.F]
  have ho := r.m.nzO
  have hz := r.m.nz
  field_simp
  ring

end Proportion
end Shear
end Moving
end Heat.Flows
