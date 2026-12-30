module

public import Heat.Normal.Degree

@[expose] public section

/-! Necessity on both exceptional fibres of the quartic dichotomy. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

theorem split_biharmonic {v : Poly} (hv : v.IsHomogeneous 6) (hq : L (L v) = 0) :
    ∃ k h : Poly, Solid 6 k ∧ Solid 4 h ∧ v = k + R*h := by
  let h : Poly := C (1/22 : ℝ) * L v
  have hp : (L v).IsHomogeneous 4 := lap_homogeneous hv
  have hh : Solid 4 h :=
    ⟨hp.C_mul _, by unfold h; rw [L_scale, hq, mul_zero]⟩
  refine ⟨v - R*h, h, ⟨hv.sub (degree_R.mul hh.1), ?_⟩, hh, (sub_add_cancel v (R*h)).symm⟩
  rw [L_sub, L_RK hh]
  unfold h
  rw [← mul_assoc, ← map_mul, show (22:ℝ)*(1/22) = 1 by norm_num, map_one, one_mul, sub_self]

theorem split_square {v : Poly} (hv : v.IsHomogeneous 6) (hne : L (L v) ≠ 0)
    (c : ℝ) (he : L v = C c * L (L v)^2) :
    ∃ (M : Mat ℝ) (a : ℝ) (k : Poly), Proj M ∧ M ≠ 0 ∧ Solid 6 k ∧
      v = k + C a * Q M^3 := by
  have hp : (L v).IsHomogeneous 4 := lap_homogeneous hv
  have hq : (L (L v)).IsHomogeneous 2 := lap_homogeneous hp
  obtain ⟨M,t,hM,hneM,eq⟩ := scaled_projection hq hne c (congrArg L he)
  have hd : 6*tr M+24 ≠ 0 := by linarith [hM.trace_nonneg]
  let a := c*t^2/(6*tr M+24)
  refine ⟨M,a,v - C a * Q M^3,hM,hneM,⟨hv.sub (((homogeneous_Q M).pow 3).C_mul a),?_⟩,
    (sub_add_cancel _ _).symm⟩
  rw [L_sub, he, eq, L_scale, cube_projection M hM, ← mul_assoc, ← map_mul,
    show a*(6*tr M+24) = c*t^2 from div_mul_cancel₀ _ hd, map_mul, map_pow]
  ring

theorem exceptional {v : Poly} (hv : v.IsHomogeneous 6)
    (h : dependentQuartic (lap v)) : First v := by
  by_cases hz : L (L v) = 0
  · exact Or.inl (split_biharmonic hv hz)
  rcases h with h | ⟨c,h⟩
  · exact (hz h).elim
  · exact Or.inr (Or.inr (Or.inl (split_square hv hz c h)))

theorem no_mark {v : Poly} (hv : v.IsHomogeneous 6)
    (h : ∀ a, transverse (lap v) a = 0) : SixFamilies v :=
  (exceptional hv (no_transverse (lap_homogeneous hv) h)).direct

theorem biharmonic_iff {v : Poly} (hv : v.IsHomogeneous 6) :
    L (L v) = 0 ↔ ∃ k h : Poly, Solid 6 k ∧ Solid 4 h ∧ v = k + R*h := by
  constructor
  · exact split_biharmonic hv
  · rintro ⟨k,h,hk,hh,rfl⟩
    rw [L_add, hk.2, zero_add, L_RK hh, L_scale, hh.2, mul_zero]

end Heat.Normal
