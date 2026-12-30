module

public import Heat.Flows.DevelopablePole
public import Heat.Flows.SpeedRelations

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

variable {T δ : Derivation ℤ K K} {z x y a b c d e f u v : K}

lemma test_add (δ : Derivation ℤ K K) (x y : K) :
    test δ (x+y) = test δ x+test δ y := by
  simp only [test,shift,map_add,mul_add]
  ring

lemma test_sub (δ : Derivation ℤ K K) (x y : K) :
    test δ (x-y) = test δ x-test δ y := by
  simp only [test,shift,map_sub,map_add,mul_sub]
  ring

lemma test_affine (hx : δ (δ x) = 0) : test δ x = 0 := by simp [test,shift,hx]

lemma test_weighted (ha : δ a = -2*a) (hx : δ (δ x) = 0) : test δ (a*x) = 0 := by
  have h : δ (δ (a*x)) = a*(2*2*x-2*2*δ x) := by
    simp only [Derivation.leibniz,smul_eq_mul,ha,hx,map_neg,map_add,d_two]
    ring
  rw [test,h]
  simp only [shift,Derivation.leibniz,smul_eq_mul,ha,hx,map_sub,map_add,map_neg,map_zero,d_two]
  ring

lemma test_g (hz : δ z = z) (hx : δ (δ x) = 0) : test δ ((1+1/z^2)*x) = 0 := by
  have he : δ (1/z^2) = -2*(1/z^2) := by
    by_cases h : z = 0
    · simp [h]
    rw [Derivation.leibniz_div,d_sq,hz,Derivation.map_one_eq_zero]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [add_mul,one_mul,test_add,test_affine hx,test_weighted he hx,add_zero]

end Developable
end Moving
end Heat.Flows
