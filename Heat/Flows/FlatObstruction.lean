module

public import Heat.Flows.FlatCurvature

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


theorem obstruction (D L : Coeff p) (v : Row p) (t : ℝ)
    (h : S.dy (S.dx v) = S.dx (S.dy v))
    (hx : S.dy (S.dx (S.dx v)) = S.dx (S.dy (S.dx v)))
    (hy : S.dy (S.dx (S.dy v)) = S.dx (S.dy (S.dy v)))
    (hd : S.act D 1 v = 0) (hl : S.op L v = scalar p t • v) :
    S.residual (D.Rop L) v +
      L.a • S.curvature (S.dx (S.dy v)) + L.b • S.curvature (S.dy (S.dy v)) = 0 := by
  have hz : S.dx 0 = 0 := cov_zero _ _
  have hk : S.op L 0 = 0 := by simp [op,dx,dy]
  rw [Coeff.Rop,normalization,hd,hz,smul_zero,smul_zero,sub_zero,sub_zero,
    ← S.commutator D L v h hx hy,hd,hl,eigen,hd,hk,smul_zero,sub_zero]

lemma curvature_sub (v w : Row p) :
    S.curvature (v-w) = S.curvature v - S.curvature w := by
  rw [eq_sub_iff_add_eq,← curvature_add,sub_add_cancel]

def parallel (S : System p) := ∀ i, S.curvature (basis p i) = 0

lemma on_first {v : Row p}
    (h : S.dy (S.dx v) = S.dx (S.dy v)) : S.curvature v = 0 := sub_eq_zero.mpr h

lemma last (D L : Coeff p) (v u : Row p)
    (h : S.curvature (S.dx v) = 0) (k : S.curvature (S.dy v) = 0)
    (ha : S.curvature (S.dx (S.dx v)) = L.b • S.curvature u)
    (hb : S.curvature (S.dx (S.dy v)) = -L.a • S.curvature u)
    (hd : S.act D 1 v = 0) :
    L.a • S.curvature (S.dx (S.dy v)) + L.b • S.curvature (S.dy (S.dy v)) =
      -(D.resultant L.a L.b) • S.curvature u := by
  rw [act,one_smul,add_eq_zero_iff_eq_neg,eq_neg_iff_add_eq_zero] at hd
  have he : S.dy (S.dy v) = - S.op D v := eq_neg_of_add_eq_zero_right hd
  rw [he,show -S.op D v = (-1 : germs p) • S.op D v by simp,curvature_scale,op]
  simp only [curvature_add,curvature_scale,ha,hb,h,k,Coeff.resultant]
  module

end System
end Flat
end Reduced
end Heat.Flows
