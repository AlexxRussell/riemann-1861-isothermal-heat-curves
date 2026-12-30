module

public import Heat.Flows.PlaneNormalize

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

variable {sq : Bool} {a b c e f u v w : ℝ}

lemma Slices.flip (h : Slices sq a b c e f u v w) : Slices sq a c b f e u w v :=
  (flip_slices sq a b c e f u v w).test (P.first_data sq).smooth poly_smooth h

lemma Slices.central (h : Slices sq a b c e f u v w) (he : e ≠ 0) (hf : f ≠ 0) :
    Listed (P.first sq) (poly a b c 0 e f u v w) := by
  rcases plane_central h.system he hf with ⟨rfl,rfl⟩|⟨hb,rfl,hk⟩|⟨hc,rfl,hk⟩
  · exact normalize_ellipse _ _ _ _ _ he hf (by rintro rfl; exact h.no_circle)
  · exact normalize_tilt _ _ _ _ _ he hf hb hk
  · exact (flip_slices sq a 0 c e f u v w).back
      (normalize_tilt _ _ _ _ _ hf he hc (by linarith))

lemma Slices.single (h : Slices sq a b c e 0 u v w) (he : e ≠ 0) :
    Listed (P.first sq) (poly a b c 0 e 0 u v w) := by
  obtain ⟨rfl,rfl,hw⟩ := h.parabola he
  exact normalize_parabola _ _ _ _ he hw

/-- Complete necessity for a plane coordinate or its square when
the transverse quadratic block is in principal axes. -/
theorem Slices.listed (h : Slices sq a b c e f u v w) :
    Listed (P.first sq) (poly a b c 0 e f u v w) := by
  rcases eq_or_ne e 0 with rfl|he <;> rcases eq_or_ne f 0 with rfl|hf
  · exact h.no_flat.elim
  · exact (flip_slices sq a b c 0 f u v w).back (h.flip.single hf)
  · exact h.single he
  · exact h.central he hf

end Quadratic.Axis
end Heat.Flows
