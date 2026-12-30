module

public import Heat.Flows.ShearSplit

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


variable {S : Frame K}

namespace Shear
variable [CharZero K]

namespace Cubic

variable {δ : Derivation ℤ K K}
  {n m b d w x y z p q r s : K}

variable {c u v : K}

omit [CharZero K] in
lemma slope (N : Jet δ n m b d) (W : Jet δ w x y z) (hw : w = c*n) :
    n*δ c = x-c*m := by
  have hh := congrArg δ hw
  rw [W.one,Derivation.leibniz,N.one,smul_eq_mul,smul_eq_mul] at hh
  linear_combination -hh

omit [CharZero K] in
lemma rates (N : Jet δ n m b d) (W : Jet δ w x y z) (hw : w = c*n)
    (hn : n ≠ 0) (hx : x-c*m ≠ 0)
    (h : Split n m b d (x-c*m) (y-c*b) (z-c*d) u v) :
    δ u = -u^2 ∧ δ v = -v^2 ∧ δ (x-c*m) = (x-c*m)*v := by
  have ht := slope N W hw
  have e : δ (x-c*m) = (x-c*m)*v := by
    rw [map_sub,W.two,Derivation.leibniz,N.two,smul_eq_mul,smul_eq_mul]
    linear_combination 2*h.axis - δ c*h.first - (2*u+v)*ht
  have f : δ (y-c*b) = (x-c*m)*(u*v-u^2) := by
    rw [map_sub,W.three,Derivation.leibniz,N.three,smul_eq_mul,smul_eq_mul]
    linear_combination 3*h.tail - δ c*h.second - (u^2+2*u*v)*ht
  have h₁ : δ u+δ v = -u^2-v^2 := by
    have hi := congrArg δ h.axis
    rw [f,Derivation.leibniz,map_add,smul_eq_mul,smul_eq_mul,e] at hi
    apply mul_left_cancel₀ hx
    linear_combination -hi
  have h₂ : 2*δ u+δ v = -2*u^2-v^2 := by
    have hi := congrArg δ h.first
    simp only [N.one,N.two,Derivation.leibniz,smul_eq_mul,map_add,d_two,mul_zero,add_zero] at hi
    apply mul_left_cancel₀ hn
    linear_combination -hi + 2*h.second - (2*u+v)*h.first
  exact ⟨by linear_combination h₂-h₁,by linear_combination 2*h₁-h₂,e⟩

end Cubic

end Shear
end Moving
end Heat.Flows
