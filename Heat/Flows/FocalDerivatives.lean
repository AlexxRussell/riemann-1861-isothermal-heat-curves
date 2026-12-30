module

public import Heat.Flows.FocalScaled

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}


namespace Val

lemma d1 (h : Val P t (t*x) a) (hr : P.R t = 1) (ht : P.T t = 0) :
    Val P t (t^2*P.D x) (-(P.D t)*a) := by
  have h' : Val P t (t^(0+1)*x) a := by simpa using h
  simpa using d 0 h' hr ht

lemma d2 (h : Val P t (t^2*x) a) (hr : P.R t = 1) (ht : P.T t = 0) :
    Val P t (t^3*P.D x) (-2*P.D t*a) := by
  convert d 1 h hr ht using 1
  ring

lemma d3 (h : Val P t (t^3*x) a) (hr : P.R t = 1) (ht : P.T t = 0) :
    Val P t (t^4*P.D x) (-3*P.D t*a) := by
  convert d 2 h hr ht using 1
  ring

lemma d4 (h : Val P t (t^4*x) a) (hr : P.R t = 1) (ht : P.T t = 0) :
    Val P t (t^5*P.D x) (-4*P.D t*a) := by
  convert d 3 h hr ht using 1
  ring

lemma r1 (h : Val P t (t*x) a) (hr : P.R t = 1) :
    Val P t (t^2*P.R x) (-a) := by
  have h' : Val P t (t^(0+1)*x) a := by simpa using h
  simpa using r 0 h' hr

lemma r2 (h : Val P t (t^2*x) a) (hr : P.R t = 1) :
    Val P t (t^3*P.R x) (-2*a) := by
  convert r 1 h hr using 1
  ring

end Val

namespace Base
variable (P : Base K) (g c : K)

def shear := P.D g - P.R c
def error := P.D (P.D g) + c * P.D g

/-- Compatibility of two independent heat snapshots with the
one-dimensional equation in the transverse label. -/
def Compatible : Prop :=
  2 * P.shear g c * (P.D (P.error g c) + c * P.error g c) =
    P.error g c * (P.error g c + 2 * P.D (P.shear g c))

end Base

end Focal
end Heat.Flows
