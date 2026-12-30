module

public import Heat.Flows.ReducedBracket

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


/-- Coefficients of the independent derivatives of orders three,
two and one after eliminating YY and XYY. -/
structure Residual (p : Labels) where
  r : germs p
  s : germs p
  m : germs p
  n : germs p
  u : germs p
  v : germs p

def Residual.act (R : Residual p) (f : germs p) :=
  R.r*X (X (X f)) + R.s*X (X (Y f)) + R.m*X (X f) + R.n*X (Y f) + R.u*X f + R.v*Y f

def Raw.normalize (J : Raw p) (D : Coeff p) : Residual p :=
  ⟨J.xxx - J.xyy*D.a,J.xxy - J.xyy*D.b,J.xx-J.xyy*(X D.a+D.c)-J.yy*D.a,
    J.xy-J.xyy*(X D.b+D.d)-J.yy*D.b,J.x-J.xyy*X D.c-J.yy*D.c,J.y-J.xyy*X D.d-J.yy*D.d⟩

theorem Raw.normalization (J : Raw p) (D : Coeff p) (f : germs p) :
    (J.normalize D).act f =
      J.act f - J.xyy*X (D.transverse f) - J.yy*D.transverse f := by
  simp only [normalize,Residual.act,act,Coeff.transverse,Coeff.op,X,diff_add,diff_mul]
  ring

def Coeff.Rop (D L : Coeff p) := (D.bracket L).normalize D

theorem Coeff.compatible {D L : Coeff p} (hf : D.transverse f = 0) :
    D.transverse (L.op f) = (D.Rop L).act f := by
  rw [Rop,Raw.normalization,← commutator,hf]
  simp [op,X,Y]

theorem Coeff.constraint {D L : Coeff p} (hf : D.transverse f = 0)
    (hg : D.transverse (L.op f) = 0) : (D.Rop L).act f = 0 :=
  (compatible hf).symm.trans hg

theorem Coeff.preserves {D L : Coeff p} (h : D.Rop L = ⟨0,0,0,0,0,0⟩)
    (hf : D.transverse f = 0) (n : ℕ) : D.transverse (L.op^[n] f) = 0 := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply',compatible ih,h]
    simp [Residual.act]

end Reduced
end Heat.Flows
