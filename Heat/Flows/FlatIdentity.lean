module

public import Heat.Flows.FlatNormal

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
variable {S : System p} {t : ℝ}


/-- In the four jet coordinates only one curvature row can survive,
and its multiplier is exactly the resultant of the two symbols. -/
theorem Normal.identity (hn : S.Normal D L t) :
    S.residual (D.Rop L) (basis p 0) =
      D.resultant L.a L.b • S.curvature (basis p 3) := by
  have hk := S.obstruction D L (basis p 0) t (hn.commute 0 (by decide))
    (by rw [hn.x];exact hn.commute 1 (by decide))
    (by rw [hn.y];exact hn.commute 2 (by decide)) hn.dd hn.ll
  rw [add_assoc,S.last D L (basis p 0) (basis p 3)
    (by rw [hn.x];exact S.on_first (hn.commute 1 (by decide)))
    (by rw [hn.y];exact S.on_first (hn.commute 2 (by decide)))
    (by rw [hn.only_last,hn.xx]) (by rw [hn.only_last,hn.xy]) hn.dd,neg_smul,
    ← sub_eq_add_neg] at hk
  exact sub_eq_zero.mp hk

theorem Normal.is_flat (hn : S.Normal D L t) (hq : IsUnit (D.resultant L.a L.b))
    (hr : flat (D.Rop L)) : S.parallel := by
  have he := hn.identity
  unfold flat at hr
  rw [hr] at he
  simp only [residual,zero_smul,add_zero] at he
  have ht : S.curvature (basis p 3) = 0 := by
    obtain ⟨q,hq⟩ := hq
    have hm := congrArg (fun z : Row p => (↑q⁻¹ : germs p) • z) he.symm
    rwa [← mul_smul,Units.inv_mul_of_eq hq,one_smul,smul_zero] at hm
  intro i
  rw [hn.only_last,ht,smul_zero]

end System

theorem construct (h : IsUnit (D.resultant L.a L.b)) (t : ℝ) :
    ∃ S : System p, S.Normal D L t := by
  obtain ⟨H,hf⟩ := fit h t
  obtain ⟨u,v,hc⟩ := H.complete (hf.unit h)
  exact ⟨_,hf.normal hc⟩

theorem all_parameters (h : IsUnit (D.resultant L.a L.b))
    (hr : flat (D.Rop L)) (t : ℝ) :
    ∃ S : System p, S.Normal D L t ∧ S.parallel := by
  obtain ⟨S,hn⟩ := construct h t
  exact ⟨S,hn,hn.is_flat h hr⟩

end Flat
end Reduced
end Heat.Flows
