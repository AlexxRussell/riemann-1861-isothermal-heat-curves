module

public import Heat.Flows.ProportionLaplacian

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
/-- The three coefficients of the affine shear equation vanish.
The fourth root x fixes the transverse scale. -/
structure Hyp (S : Frame K) (x : K) : Prop extends Data S where
  nonnormal : S.B ≠ 0
  ro : S.R S.O = 2*S.f*S.O
  side : S.D S.O = 2*S.h*S.O
  brackets : Brackets S
  root : S.O*x^4 = 1
  first : leading S = 0
  second : middle S = 0
  third : last S = 0

def q (S : Frame K) := -S.f/2
def E (S : Frame K) := (-2/S.h) • S.D
def D (S : Frame K) := S.R+(-q S) • E S
def η (S : Frame K) := E S (q S)

variable (S : Frame K)

lemma e (t : K) : E S t = -2/S.h*S.D t := rfl
lemma d (t : K) : D S t = S.R t+(-q S)*E S t := rfl
lemma r (t : K) : S.R t = D S t+q S*E S t := by rw [d]; ring

lemma fourth (δ : Derivation ℤ K K) (x : K) : δ (x^4) = 4*x^3*δ x := by
  rw [pow_succ,pow_succ,Derivation.leibniz,smul_eq_mul,smul_eq_mul,Derivation.leibniz,
    smul_eq_mul,smul_eq_mul,d_sq]
  ring

end Exceptional
end Shear
end Moving
end Heat.Flows
