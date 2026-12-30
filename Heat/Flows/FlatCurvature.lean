module

public import Heat.Flows.FlatProduct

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


lemma cancellation (D L : Coeff p) (v : Row p)
    (h : S.dy (S.dx v) = S.dx (S.dy v))
    (hx : S.dy (S.dx (S.dx v)) = S.dx (S.dy (S.dx v)))
    (hy : S.dy (S.dx (S.dy v)) = S.dx (S.dy (S.dy v))) :
    S.frozen D L 1 v = S.frozen L D 0 v + S.op L (S.dy (S.dy v)) +
      L.a • S.curvature (S.dx (S.dy v)) + L.b • S.curvature (S.dy (S.dy v)) := by
  simp only [frozen,act,op,curvature,h,hx,hy]
  module

lemma op_add (L : Coeff p) (v w : Row p) :
    S.op L (v+w) = S.op L v + S.op L w := by
  simpa only [act,zero_smul,add_zero] using S.add L 0 v w

theorem commutator (D L : Coeff p) (v : Row p)
    (h : S.dy (S.dx v) = S.dx (S.dy v))
    (hx : S.dy (S.dx (S.dx v)) = S.dx (S.dy (S.dx v)))
    (hy : S.dy (S.dx (S.dy v)) = S.dx (S.dy (S.dy v))) :
    S.act D 1 (S.op L v) - S.op L (S.act D 1 v) = S.raw (D.bracket L) v +
      L.a • S.curvature (S.dx (S.dy v)) + L.b • S.curvature (S.dy (S.dy v)) := by
  have he := S.composition D L 1 v h hx hy
  have hk := S.composition L D 0 v h hx hy
  simp only [act,zero_smul,add_zero] at hk
  rw [he,act,one_smul,op_add,hk,Coeff.bracket,raw_minus,cancellation _ _ _ _ h hx hy]
  abel

theorem normalization (J : Raw p) (D : Coeff p) (v : Row p) :
    S.residual (J.normalize D) v =
    S.raw J v - J.xyy • S.dx (S.act D 1 v) - J.yy • S.act D 1 v := by
  simp only [residual,Raw.normalize,raw,act,op,one_smul,dx_add,dx_scale]
  module

lemma eigen (D : Coeff p) (v : Row p) (t : ℝ) :
    S.act D 1 (scalar p t • v) = scalar p t • S.act D 1 v := by
  simp [act,op,dx,dy,cov_scale]
  module

end System
end Flat
end Reduced
end Heat.Flows
