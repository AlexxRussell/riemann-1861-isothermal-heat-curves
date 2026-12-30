module

public import Heat.Flows.FlatDetection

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


/-- Flatness at two spectral parameters detects the six residual
coefficients without a search over all real parameters. -/
theorem two_parameter (hq : IsUnit (D.resultant L.a L.b))
    {S T : System p} (hs : S.Normal D L 0) (ht : T.Normal D L 1) :
    flat (D.Rop L) ↔ S.parallel ∧ T.parallel := by
  refine ⟨fun h => ⟨hs.is_flat hq h,ht.is_flat hq h⟩,fun h => ?_⟩
  exact detects hq hs ht (by rw [hs.identity,h.1,smul_zero]) (by rw [ht.identity,h.2,smul_zero])

theorem criterion (hq : IsUnit (D.resultant L.a L.b)) :
    flat (D.Rop L) ↔ ∀ t : ℝ, ∃ S : System p, S.Normal D L t ∧ S.parallel := by
  refine ⟨all_parameters hq,fun h => ?_⟩
  obtain ⟨_,hs,he⟩ := h 0
  obtain ⟨_,ht,hk⟩ := h 1
  exact (two_parameter hq hs ht).mpr ⟨he,hk⟩

theorem definite (he : D.elliptic) (hne : evaluate p L.a ≠ 0 ∨ evaluate p L.b ≠ 0) :
    flat (D.Rop L) ↔ ∀ t : ℝ, ∃ S : System p, S.Normal D L t ∧ S.parallel :=
  criterion (unit_of_ne (Coeff.coprime he hne))

end Flat
end Reduced
end Heat.Flows
