module

public import Heat.Mixed.Simple
public import Heat.Mixed.Axial

@[expose] public section

/-! The mixed rule is exhausted by binary, axial and radial forms, the five
types of Family 5, and Family 6. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

theorem mixed_classification {v : Poly} (hv : v.IsHomogeneous 6)
    (h : R5 v (L v) (L (L v))) : SixFamilies v := by
  have hq : (L (L v)).IsHomogeneous 2 := lap_homogeneous (lap_homogeneous hv)
  rcases rotate_axial _ hq with ⟨A,a,b,hA,he⟩ | ⟨A,a,b,c,hA,hab,hbc,hac,ha,hb,he⟩
  · have h' := h.rotate_by A
    rw [he,← L_rotate A hA] at h'
    rw [← L_rotate A hA,← L_rotate A hA] at he
    apply (six_rotate_iff _ hA).mp
    exact axial_R5 (hv.aeval (lin A) (homogeneous_lin A)) a b he h'
  · have h' := h.rotate_by A
    rw [he,← L_rotate A hA] at h'
    rw [← L_rotate A hA,← L_rotate A hA] at he
    apply (six_rotate_iff _ hA).mp
    exact simple_R5 (hv.aeval (lin A) (homogeneous_lin A)) he h' ha hb hab hbc hac

theorem quadratic_reduction {v : Poly} (hv : v.IsHomogeneous 6) (had : Admissible v) :
    SixFamilies v ∨ R4 v (L v) (L (L v)) := by
  rcases principal_alternatives hv had with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  exact Or.inl (mixed_classification hv h)

end Heat.Normal
