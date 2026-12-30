module

public import Heat.Flows.FocalCommute

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

namespace Extension
variable {u : K} [CharZero K] [Fact (¬ IsSquare u)]
open QuadraticAlgebra
local notation "F" => QuadraticAlgebra K u 0

local notation "ι" => algebraMap K F

variable {P : Base K} {g c w : K} (ht : P.T u = 0)

lemma r (x : K) : (extend P ht).R (ι x) = ι (P.R x) := scalar _ _
lemma d (x : K) : (extend P ht).D (ι x) = ι (P.D x) := scalar _ _
lemma t (x : K) : (extend P ht).T (ι x) = ι (P.T x) := scalar _ _

lemma compatible (hc : P.Compatible g c) : (extend P ht).Compatible (ι g) (ι c) := by
  unfold Base.Compatible Base.error Base.shear at hc ⊢
  have he := congrArg ι hc
  simpa only [map_mul,map_add,map_sub,map_ofNat,d,r,Derivation.leibniz,smul_eq_mul] using he

lemma variation (hv : Variation P g (g^2/4-u) c w) :
    Variation (extend P ht) (ι g) ((ι g)^2/4-ι u) (ι c) (ι w) := by
  constructor
  · rw [t,hv.tc,map_zero]
  · simpa only [map_mul,map_pow,map_neg,map_sub,map_ofNat,map_div₀,r]
      using congrArg ι hv.riccati
  · simpa only [map_mul,map_add,map_zero,map_ofNat,r,d] using congrArg ι hv.law

omit [CharZero K] [Fact (¬ IsSquare u)] in
lemma sqrt_sq : (⟨0,1⟩ : F)^2 = ι u := by
  rw [pow_two]
  apply QuadraticAlgebra.ext <;> simp

include ht in
lemma descend (rg : P.R g = -g^2/2-2*u) (ru : P.R u = -2*g*u) (tg : P.T g = 0)
    (hv : Variation P g (g^2/4-u) c w) (hc : P.Compatible g c) : P.D g = 0 := by
  have hs : (⟨0,1⟩ : F) ≠ 0 := fun he => one_ne_zero (congrArg QuadraticAlgebra.im he)
  have he : (extend P ht).D (ι g) = 0 := by
    refine rigid_of_square ?_ ?_ ?_ ?_ hs sqrt_sq (variation ht hv) (compatible ht hc)
    · rw [r,rg,map_sub,map_div₀,map_neg,map_pow,map_mul,map_ofNat]
    · rw [r,ru,map_mul,map_mul,map_neg,map_ofNat]
    · rw [t,tg,map_zero]
    · rw [t,ht,map_zero]
  rw [d] at he
  exact (ι).injective (by rw [he,map_zero])

end Extension

end Focal
end Heat.Flows
