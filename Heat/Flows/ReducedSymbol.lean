module

public import Heat.Flows.SheetRows

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


/-- Real analytic coordinates. The transverse equation is normalized
to make the coefficient of ∂yy one. The reduced evolution has no
∂yy term. Neither coefficient array is assumed constant. -/
structure Coeff (p : Labels) where
  a : germs p
  b : germs p
  c : germs p
  d : germs p

namespace Coeff

def op (A : Coeff p) (f : germs p) :=
  A.a*X (X f) + A.b*X (Y f) + A.c*X f + A.d*Y f

def transverse (A : Coeff p) (f : germs p) := A.op f + Y (Y f)

def elliptic (A : Coeff p) := (evaluate p A.b)^2 < 4*evaluate p A.a

/-- First-order terms in the Leibniz rule. The switch k is the
coefficient of the remaining pure second derivative. -/
def left (A : Coeff p) (u : germs p) := 2*A.a*X u + A.b*Y u
def right (A : Coeff p) (k u : germs p) := A.b*X u + 2*k*Y u
def applyOp (A : Coeff p) (k f : germs p) := A.op f + k*Y (Y f)

theorem product (A : Coeff p) (k f g : germs p) :
    A.applyOp k (f*g) = f*A.applyOp k g + A.applyOp k f*g +
      A.left f * X g + A.right k f * Y g := by
  simp only [applyOp,op,left,right,X,Y,diff_mul,diff_add]
  ring

theorem add (A : Coeff p) (k f g : germs p) :
    A.applyOp k (f+g) = A.applyOp k f + A.applyOp k g := by
  simp only [applyOp,op,X,Y,diff_add]
  ring

end Coeff

/-- The commutator before eliminating the two remaining mixed terms. -/
structure Raw (p : Labels) where
  xxx : germs p
  xxy : germs p
  xyy : germs p
  xx : germs p
  xy : germs p
  yy : germs p
  x : germs p
  y : germs p

def Raw.act (A : Raw p) (f : germs p) := A.xxx*X (X (X f)) + A.xxy*X (X (Y f)) +
  A.xyy*X (Y (Y f)) + A.xx*X (X f) + A.xy*X (Y f) + A.yy*Y (Y f) + A.x*X f + A.y*Y f

def Raw.minus (A B : Raw p) : Raw p :=
  ⟨A.xxx-B.xxx,A.xxy-B.xxy,A.xyy-B.xyy,A.xx-B.xx,A.xy-B.xy,A.yy-B.yy,A.x-B.x,A.y-B.y⟩

theorem Raw.minus_act (A B : Raw p) (f : germs p) :
    (A.minus B).act f = A.act f-B.act f := by simp only [minus,act];ring

end Reduced
end Heat.Flows
