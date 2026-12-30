module

public import Heat.Flows.FlatHessian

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


structure Fit (D L : Coeff p) (t : ℝ) (H : Hessian p) : Prop where
  trans : D.a • H.xx + D.b • H.xy + D.c • basis p 1 + D.d • basis p 2 + H.yy = 0
  spec : L.a • H.xx + L.b • H.xy + L.c • basis p 1 + L.d • basis p 2 =
    scalar p t • basis p 0
  xx : H.xx 3 = L.b
  xy : H.xy 3 = -L.a
  yy : H.yy 3 = -D.a*L.b+D.b*L.a

lemma bezout (h : IsUnit (D.resultant L.a L.b)) :
    ∃ r s : germs p, L.a*r + L.b*s = 1 := by
  obtain ⟨q,hq⟩ := h
  refine ⟨(↑q⁻¹ : germs p) * (L.a-L.b*D.b),↑q⁻¹ * (L.b * D.a),?_⟩
  calc
    _ = (↑q⁻¹ : germs p) * D.resultant L.a L.b := by unfold Coeff.resultant; ring
    _ = 1 := Units.inv_mul_of_eq hq

lemma fit_with (D L : Coeff p) (r s : germs p) (hq : L.a*r + L.b*s = 1) (t : ℝ) :
    let m := scalar p t • basis p 0 - L.c • basis p 1 - L.d • basis p 2
    let u := r • m + L.b • basis p 3
    let v := s • m - L.a • basis p 3
    let w := -(D.a • u + D.b • v + D.c • basis p 1 + D.d • basis p 2)
    Fit D L t ⟨u,v,w⟩ := by
  let m := scalar p t • basis p 0 - L.c • basis p 1 - L.d • basis p 2
  let u := r • m + L.b • basis p 3
  let v := s • m - L.a • basis p 3
  let w := -(D.a • u + D.b • v + D.c • basis p 1 + D.d • basis p 2)
  have hm : m 3 = 0 := by simp [m,basis]
  have hu : u 3 = L.b := by simp [u,hm,basis]
  have hv : v 3 = -L.a := by simp [v,hm,basis]
  refine ⟨add_neg_cancel _,?_,hu,hv,?_⟩
  · change L.a • u + L.b • v + _ + _ = _
    calc
      _ = (L.a*r + L.b*s) • m + L.c • basis p 1 + L.d • basis p 2 := by unfold u v;module
      _ = _ := by rw [hq,one_smul];unfold m;abel
  · change w 3 = _
    simp [w,hu,hv,basis]
    ring

theorem fit (h : IsUnit (D.resultant L.a L.b)) (t : ℝ) :
    ∃ H, Fit D L t H := by
  obtain ⟨r,s,hq⟩ := bezout h
  exact ⟨_,fit_with D L r s hq t⟩

lemma Fit.unit {H : Hessian p} {t : ℝ} (hf : Fit D L t H)
    (h : IsUnit (D.resultant L.a L.b)) : IsUnit (H.xy 3 ^ 2-H.xx 3*H.yy 3) := by
  rw [hf.xx,hf.xy,hf.yy]
  convert h using 1
  unfold Coeff.resultant
  ring

end Flat
end Reduced
end Heat.Flows
