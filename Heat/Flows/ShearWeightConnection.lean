module

public import Heat.Flows.EulerFormPolynomial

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


namespace Exceptional
/-- Weighted derivative along the first coordinate. -/
def W (S : Frame K) (o : K) (k : ℤ) (y : K) := D S y + (k : K)*o*y

variable {S : Frame K} {o a b x : K}

namespace Coeff

lemma int (n : ℤ) : Coeff S (n : K) :=
  ⟨S.T.map_intCast n,(E S).map_intCast n⟩

lemma num (n : ℕ) [n.AtLeastTwo] : Coeff S (OfNat.ofNat n : K) :=
  ⟨S.T.map_natCast n,(E S).map_natCast n⟩

lemma weighted [CharZero K] (h : Hyp S x) (ho : Coeff S o) (k : ℤ) (ha : Coeff S a) :
    Coeff S (W S o k a) := (h.dc ha).add (((int k).mul ho).mul ha)

end Coeff

lemma W.zero : W S o 0 a = D S a := by simp [W]

lemma W.product (S : Frame K) (o : K) (k l : ℤ) (a b : K) :
    W S o (k+l) (a*b) = W S o k a*b+a*W S o l b := by
  simp only [W,Derivation.leibniz,smul_eq_mul,Int.cast_add]
  ring

lemma W.sum (S : Frame K) (o : K) (k : ℤ) (a b : K) :
    W S o k (a+b) = W S o k a+W S o k b := by unfold W; rw [map_add]; ring

end Exceptional
end Shear
end Moving
end Heat.Flows
