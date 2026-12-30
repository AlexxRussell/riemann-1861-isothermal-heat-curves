module

public import Heat.Pencil.Conjugate

@[expose] public section

/-! The quadratic-pencil alternative and the complete sextic classification. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

theorem pencil_classification {v : Poly} (hv : v.IsHomogeneous 6)
    (h : R4 v (L v) (L (L v))) : SixFamilies v := by
  have hq : (L (L v)).IsHomogeneous 2 := lap_homogeneous (lap_homogeneous hv)
  by_cases hz : L (L v) = 0
  · exact (exceptional hv (Or.inl hz)).direct
  obtain ⟨H,hH,hi,hp,hg⟩ := h
  by_cases hc : IsRelPrime H (L (L v))
  · have hn : H ≠ 0 := by simpa using hi 0
    obtain ⟨F,G,hF,hG,e⟩ := hp
    have w : Pencil v H (L (L v)) :=
      ⟨hH,hq,hn,hz,hc,⟨F,G,hF.linear,hG.linear,e⟩,Plane.second ..⟩
    rcases classify_cubic w hg with ht | hr | hc'
    · exact tangent_classification ht
    · exact real_cubes_classification hr
    · exact conjugate_classification hc' hz
  exact common_binary hv hH hq hz hi hc hp hg rfl

/-- Theorem 1.1 in polynomial coordinates. Both the rank condition and
membership of the displayed families include the zero sextic. -/
theorem classification (v : Poly) :
    (v.IsHomogeneous 6 ∧ Admissible v) ↔ SixFamilies v := by
  constructor
  · rintro ⟨hv,had⟩
    exact (quadratic_reduction hv had).elim id (pencil_classification hv)
  exact fun h => ⟨h.degree,h.sound⟩

end Heat.Normal
