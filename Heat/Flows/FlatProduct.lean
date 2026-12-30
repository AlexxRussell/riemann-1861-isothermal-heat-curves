module

public import Heat.Flows.FlatConnection

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}

namespace System
variable (S : System p)


def op (D : Coeff p) (v : Row p) :=
  D.a • S.dx (S.dx v) + D.b • S.dx (S.dy v) + D.c • S.dx v + D.d • S.dy v

def act (D : Coeff p) (k : germs p) (v : Row p) := S.op D v + k • S.dy (S.dy v)

lemma add (D : Coeff p) (k : germs p) (u v : Row p) :
    S.act D k (u+v) = S.act D k u + S.act D k v := by
  simp only [act,op,dx_add,dy_add,smul_add]
  abel

lemma product (D : Coeff p) (k f : germs p) (v : Row p) :
    S.act D k (f • v) = f • S.act D k v + D.applyOp k f • v +
      D.left f • S.dx v + D.right k f • S.dy v := by
  simp only [act,op,Coeff.applyOp,Coeff.op,Coeff.left,Coeff.right,
    dx_scale,dy_scale,dx_add,dy_add]
  module

def raw (J : Raw p) (v : Row p) :=
  J.xxx • S.dx (S.dx (S.dx v)) + J.xxy • S.dx (S.dx (S.dy v)) +
  J.xyy • S.dx (S.dy (S.dy v)) + J.xx • S.dx (S.dx v) + J.xy • S.dx (S.dy v) +
  J.yy • S.dy (S.dy v) + J.x • S.dx v + J.y • S.dy v

lemma raw_minus (J K : Raw p) (v : Row p) :
    S.raw (J.minus K) v = S.raw J v - S.raw K v := by
  simp only [raw,Raw.minus]
  module

def residual (R : Residual p) (v : Row p) :=
  R.r • S.dx (S.dx (S.dx v)) + R.s • S.dx (S.dx (S.dy v)) +
    R.m • S.dx (S.dx v) + R.n • S.dx (S.dy v) + R.u • S.dx v + R.v • S.dy v

def frozen (D L : Coeff p) (k : germs p) (v : Row p) :=
  L.a • S.act D k (S.dx (S.dx v)) + L.b • S.act D k (S.dx (S.dy v)) +
  L.c • S.act D k (S.dx v) + L.d • S.act D k (S.dy v)

lemma composition (D L : Coeff p) (k : germs p) (v : Row p)
    (h : S.dy (S.dx v) = S.dx (S.dy v))
    (hx : S.dy (S.dx (S.dx v)) = S.dx (S.dy (S.dx v)))
    (hy : S.dy (S.dx (S.dy v)) = S.dx (S.dy (S.dy v))) :
    S.act D k (S.op L v) = S.frozen D L k v + S.raw (D.terms L k) v := by
  rw [op]
  simp only [add,product,frozen,raw,Coeff.terms,h,hx,hy]
  module

end System
end Flat
end Reduced
end Heat.Flows
