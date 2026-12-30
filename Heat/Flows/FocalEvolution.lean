module

public import Heat.Flows.FocalRigidity

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}

namespace Base
variable (P : Base K) (g c q x y : K)

/-- The reduced heat operator and transverse equation. -/
def evolution := P.R (P.R x) + g * P.R x + q * P.D x
def remainder := -P.R (P.R c) - g*P.R c - q*P.D c - 2*c*P.D q + P.error q c

def jac := P.R x * P.D y - P.R y * P.D x
def jet := P.D (P.R x) * P.D y - P.D (P.R y) * P.D x

lemma error_add :
    P.error (x+y) c = P.error x c + P.error y c := by
  simp only [error,map_add]
  ring

lemma error_mul :
    P.error (x*y) c = P.error x c*y + x*P.error y c + 2*P.D x*P.D y := by
  simp only [error,map_add,Derivation.leibniz,smul_eq_mul]
  ring

lemma error_R (hx : P.T x = 0) :
    P.error (P.R x) c = P.R (P.error x c) - P.R c*P.D x := by
  rw [error,error,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,
    P.comm _ (P.preserveD _ hx),P.comm _ hx]
  ring

lemma error_D : P.error (P.D x) c = P.D (P.error x c) - P.D c*P.D x := by
  rw [error,error,map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  ring

/-- The three conditions obtained from a basic snapshot and its first
and second spatial Laplacians. -/
structure Mode (P : Base K) (g q c x : K) : Prop where
  basic : P.T x = 0
  constraint : P.error x c = 0
  next : P.error (P.evolution g q x) c = 0

end Base

end Focal
end Heat.Flows
