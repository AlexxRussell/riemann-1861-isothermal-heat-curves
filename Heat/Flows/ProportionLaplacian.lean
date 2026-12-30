module

public import Heat.Flows.ProportionGradient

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

lemma laplacian (r : Coordinates U E S) (k : Scales U E S) (h : Data S)
    {x : K} (hx : S.T x = 0) (hl : S.T (U.lap x) = 0) :
    S.D (S.D x)+(S.Q+S.h)*S.D x = 0 ∧
    U.lap x = (S.R (S.R x)+(S.A-S.f)*S.R x)/S.O+S.P*S.D x := by
  have e := h.basic
  have hr := e.preserveR _ hx
  have hd := e.preserveD _ hx
  have hi : (S.D (S.D x)+(S.Q+S.h)*S.D x)*S.z+
      ((S.R (S.R x)+(S.A-S.f)*S.R x)/S.O+S.P*S.D x-U.lap x) = 0 := by
    rw [quotient r k hx h.w]
    ring
  obtain ⟨ha,hb⟩ := affine_zero e (he := hi)
    (by simp [Derivation.leibniz,e.preserveD _ hd,hd,e.tQ,e.th])
    (by simp [Derivation.leibniz_div,Derivation.leibniz,e.preserveR _ hr,hr,e.tA,
      e.tf,e.tO,e.tP,hd,hl])
  exact ⟨ha,(sub_eq_zero.mp hb).symm⟩

end Proportion
end Shear
end Moving
end Heat.Flows
