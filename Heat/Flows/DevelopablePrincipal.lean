module

public import Heat.Flows.DevelopableObstruction

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

lemma second {P D δ : Derivation ℤ K K} {a b x : K}
    (h : ∀ u, P u = a*D u+b*δ u) (hc : δ (D x) = D (δ x)) (hx : δ (δ x) = 0) :
    P (P x) = a^2*D (D x)+2*a*b*D (δ x)+P a*D x+P b*δ x := by
  rw [h x,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,h (D x),h (δ x),hx,hc]
  ring

namespace Laws

variable {F : Plane K} (h : Laws F)
include h

lemma dir (x : K) : F.P x = (-1/F.s)*F.D x+((F.l+F.a)/F.s)*F.δ x := by
  have hs := h.width
  have hl := h.nz
  rw [F.D_apply,F.δ_apply,F.v]
  field_simp
  ring

omit h in
lemma ruling (x : K) : F.L x = 1*F.D x+(-F.a)*F.δ x := by
  rw [F.D_apply]
  ring

lemma slope : F.P (-1/F.s) = (F.l+F.a)/F.s^2 := by
  simp [Derivation.leibniz_div,h.ps]
  rw [mul_comm,div_eq_mul_inv]

end Laws

end Developable
end Moving
end Heat.Flows
