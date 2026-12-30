module

public import Heat.Flows.ShearJet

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

/-- Compare the complete order-six Taylor data of a rank-one matrix. -/
structure RankOne (n m b d w x y z p q r s : K) : Prop where
  zero : w^2 = n*p
  one : 2*w*x = n*q+m*p
  two : x^2+2*w*y = n*r+m*q+b*p
  three : 2*w*z+2*x*y = n*s+m*r+b*q+d*p
  four : y^2+2*x*z = m*s+b*r+d*q
  five : 2*y*z = b*s+d*r
  six : z^2 = d*s

lemma compare (N : Jet δ n m b d) (W : Jet δ w x y z) (P : Jet δ p q r s)
    (h : w^2 = n*p) : RankOne n m b d w x y z p q r s := by
  have a : 2*w*x = n*q+m*p := by
    have ht := congrArg δ h
    simp only [d_sq,Derivation.leibniz,smul_eq_mul,N.one,W.one,P.one] at ht
    linear_combination ht
  have c : x^2+2*w*y = n*r+m*q+b*p := by
    have ht := congrArg δ a
    simp only [map_add,Derivation.leibniz,smul_eq_mul,d_two,N.one,N.two,W.one,W.two,
      P.one,P.two] at ht
    linear_combination ht/2
  have e : 2*w*z+2*x*y = n*s+m*r+b*q+d*p := by
    have ht := congrArg δ c
    simp only [map_add,Derivation.leibniz,smul_eq_mul,d_two,d_sq,N.one,N.two,N.three,
      W.one,W.two,W.three,P.one,P.two,P.three] at ht
    linear_combination ht/3
  have f : y^2+2*x*z = m*s+b*r+d*q := by
    have ht := congrArg δ e
    simp only [map_add,Derivation.leibniz,smul_eq_mul,d_two,N.one,N.two,N.three,N.four,
      W.one,W.two,W.three,W.four,P.one,P.two,P.three,P.four] at ht
    linear_combination ht/4
  have g : 2*y*z = b*s+d*r := by
    have ht := congrArg δ f
    simp only [map_add,Derivation.leibniz,smul_eq_mul,d_two,d_sq,N.two,N.three,N.four,
      W.two,W.three,W.four,P.two,P.three,P.four] at ht
    linear_combination ht/5
  refine ⟨h,a,c,e,f,g,?_⟩
  have ht := congrArg δ g
  simp only [map_add,Derivation.leibniz,smul_eq_mul,d_two,N.three,N.four,
    W.three,W.four,P.three,P.four] at ht
  linear_combination ht/6

end Cubic

end Shear
end Moving
end Heat.Flows
