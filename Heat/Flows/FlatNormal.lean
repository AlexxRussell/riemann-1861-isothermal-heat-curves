module

public import Heat.Flows.FlatSymbol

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


@[simp] lemma dx_basis (i : Fin 4) : S.dx (basis p i) = S.horizontal i := cov_basis _ _ _
@[simp] lemma dy_basis (i : Fin 4) : S.dy (basis p i) = S.vertical i := cov_basis _ _ _

theorem components (v : Row p) :
    v = v 0 • basis p 0 + v 1 • basis p 1 + v 2 • basis p 2 + v 3 • basis p 3 := by
  funext i
  fin_cases i <;> simp [basis]

structure Normal (D L : Coeff p) (t : ℝ) : Prop where
  x : S.dx (basis p 0) = basis p 1
  y : S.dy (basis p 0) = basis p 2
  dd : S.act D 1 (basis p 0) = 0
  ll : S.op L (basis p 0) = scalar p t • basis p 0
  commute : ∀ i : Fin 4, i ≠ 3 → S.dy (S.dx (basis p i)) = S.dx (S.dy (basis p i))
  xx : S.dx (S.dx (basis p 0)) 3 = L.b
  xy : S.dx (S.dy (basis p 0)) 3 = -L.a

end System

lemma Fit.normal {H : Hessian p} {t : ℝ} {u v : Row p} (hf : Fit D L t H)
    (hc : H.Closed (H.frame u v)) : (H.frame u v).Normal D L t := by
  let S := H.frame u v
  have hx : S.dx (basis p 0) = basis p 1 := S.dx_basis _
  have hy : S.dy (basis p 0) = basis p 2 := S.dy_basis _
  have hxx : S.dx (basis p 1) = H.xx := S.dx_basis _
  have hxy : S.dx (basis p 2) = H.xy := S.dx_basis _
  have hyx : S.dy (basis p 1) = H.xy := S.dy_basis _
  have hyy : S.dy (basis p 2) = H.yy := S.dy_basis _
  change S.Normal D L t
  refine ⟨hx,hy,?_,?_,?_,by rw [hx,hxx,hf.xx],by rw [hy,hxy,hf.xy]⟩
  · rw [System.act,System.op,hx,hy,hxx,hxy,hyy,one_smul];exact hf.trans
  · rw [System.op,hx,hy,hxx,hxy];exact hf.spec
  · intro i hi
    fin_cases i
    · exact (congrArg S.dy hx).trans (hyx.trans (hxy.symm.trans (congrArg S.dx hy.symm)))
    · exact (congrArg S.dy hxx).trans (hc.1.trans (congrArg S.dx hyx.symm))
    · exact (congrArg S.dy hxy).trans (hc.2.trans (congrArg S.dx hyy.symm))
    · exact (hi rfl).elim

namespace System
variable {S : System p} {t : ℝ}

theorem Normal.only_last (hn : S.Normal D L t) (v : Row p) :
    S.curvature v = v 3 • S.curvature (basis p 3) := by
  conv_lhs => rw [components v]
  simp only [curvature_add,curvature_scale,on_first _ (hn.commute 0 (by decide)),
    on_first _ (hn.commute 1 (by decide)),on_first _ (hn.commute 2 (by decide)),
    smul_zero,zero_add]

end System
end Flat
end Reduced
end Heat.Flows
