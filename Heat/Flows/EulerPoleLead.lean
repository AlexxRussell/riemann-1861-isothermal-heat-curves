module

public import Heat.Flows.ExceptionalMultiple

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
/-- The coefficient after multiplication by (x-r)^m and evaluation
at r. It can be zero when the actual pole has smaller order. -/
def Lead (S : Frame K) (x r : K) (m : ℕ) (y a : K) :=
  At S x r ((x-r)^m*y) a

namespace Lead
variable {S : Frame K} {x r y z a b : K} {m n : ℕ}

lemma regular (hy : At S x r y a) : Lead S x r 0 y a := by
  unfold Lead
  simpa using hy

lemma trivial (k : Lead S x r m y a) : Integral S x r ((x-r)^m*y) := ⟨_,k⟩

lemma add (h : Lead S x r m y a) (k : Lead S x r m z b) :
    Lead S x r m (y+z) (a+b) := by
  unfold Lead at *
  rw [mul_add]
  exact h.add k

lemma sub (h : Lead S x r m y a) (k : Lead S x r m z b) :
    Lead S x r m (y-z) (a-b) := by
  unfold Lead at *
  rw [mul_sub]
  exact h.sub k

lemma mul (h : Lead S x r m y a) (k : Lead S x r n z b) :
    Lead S x r (m+n) (y*z) (a*b) := by
  unfold Lead at *
  convert h.mul k using 1
  rw [pow_add]; ring

lemma sq (h : Lead S x r m y a) : Lead S x r (m+m) (y^2) (a^2) := by
  simpa only [pow_two] using h.mul h

lemma scale (h : Lead S x r m y a) (k : At S x r z b) :
    Lead S x r m (z*y) (b*a) := by simpa only [zero_add] using (regular k).mul h

lemma divide (h : Lead S x r m y a) (k : Coeff S z) :
    Lead S x r m (y/z) (a/z) := by
  rw [div_eq_mul_inv,mul_comm y,div_eq_mul_inv,mul_comm a]
  exact h.scale k.inv.val

end Lead

end Exceptional
end Shear
end Moving
end Heat.Flows
