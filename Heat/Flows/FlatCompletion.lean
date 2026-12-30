module

public import Heat.Flows.FlatDomain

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

variable {U : Set Labels} {u v : Row p} {r s k : germs p} {H : Hessian p}


structure WideCoeffs (U : Set Labels) (D : Coeff p) : Prop where
  a : Wide U D.a
  b : Wide U D.b
  c : Wide U D.c
  d : Wide U D.d

structure WideHessian (U : Set Labels) (H : Hessian p) : Prop where
  xx : WideRow U H.xx
  xy : WideRow U H.xy
  yy : WideRow U H.yy

lemma wide_fit (hd : WideCoeffs U D) (hl : WideCoeffs U L)
    (hr : Wide U r) (hs : Wide U s) (hq : L.a*r + L.b*s = 1) (t : ℝ) :
    ∃ H, Fit D L t H ∧ WideHessian U H := by
  have hm := (((Wide.const (p := p) (U := U) t).scale (WideRow.base 0)).minus
    (hl.c.scale (WideRow.base 1))).minus (hl.d.scale (WideRow.base 2))
  have hx := (hr.scale hm).plus (hl.b.scale (WideRow.base 3))
  have hy := (hs.scale hm).minus (hl.a.scale (WideRow.base 3))
  have hz := ((((hd.a.scale hx).plus (hd.b.scale hy)).plus (hd.c.scale (WideRow.base 1))).plus
    (hd.d.scale (WideRow.base 2))).neg
  exact ⟨_,fit_with D L r s hq t,hx,hy,hz⟩

lemma WideHessian.frame (h : WideHessian U H) (hu : WideRow U u) (hv : WideRow U v) :
    WideTable U (H.frame u v).horizontal ∧ WideTable U (H.frame u v).vertical := by
  constructor
  · intro i
    fin_cases i
    · exact WideRow.base _
    · exact h.xx
    · exact h.xy
    · exact hu
  intro i
  fin_cases i
  · exact WideRow.base _
  · exact h.xy
  · exact h.yy
  · exact hv

lemma wide_complete (h : WideHessian U H) (hk : Wide U k)
    (he : k * ((-H.xy 3)^2 + H.xx 3 * (-H.yy 3)) = 1) :
    ∃ u v, H.Closed (H.frame u v) ∧ WideRow U u ∧ WideRow U v := by
  obtain ⟨hx,hy⟩ := h.frame WideRow.zero WideRow.zero
  have hm := (hx.act h.xy e₁).minus (hy.act h.xx e₂)
  have hn := (hx.act h.yy e₁).minus (hy.act h.xy e₂)
  exact ⟨_,_,H.complete_with k he,
    hk.scale ((((h.xy 3).neg).scale hm).plus ((h.xx 3).scale hn)),
    hk.scale ((((h.yy 3).neg).scale hm).minus ((h.xy 3).neg.scale hn))⟩

end Flat
end Reduced
end Heat.Flows
