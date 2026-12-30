module

public import Heat.Helmholtz.Criterion
public import Heat.Helmholtz.Depends

@[expose] public section

/-! The determinant propagates by analyticity. The condition that must be
tested on the full ball is strict positivity of the sum of squared minors. -/

noncomputable section
namespace Heat.Helmholtz.Taylor
open Flows Real Matrix Set Filter MeasureTheory Cyl
open scoped Topology ContDiff

variable {a b c a' b' c' : Scalar} {x : Point} {B : Set Point}

def tripleDet (a b c : Scalar) (x : Point) := gradient c x ⬝ᵥ tangent a b x

def minors (a b c : Scalar) (x : Point) :=
  tangent a b x ⬝ᵥ tangent a b x + tangent b c x ⬝ᵥ tangent b c x +
    tangent c a x ⬝ᵥ tangent c a x

lemma rotate_det (a b c : Scalar) (x : Point) : tripleDet a b c x = tripleDet b c a x := by
  rw [tripleDet,tripleDet,tangent,tangent,dotProduct_comm,cross_dot]

lemma rotate_plane (h : planeRank a b c x) : planeRank b c a x := by
  unfold planeRank
  rw [Set.pair_comm (gradient c x),Set.insert_comm]
  exact h

lemma positive_iff :
    0 < minors a b c x ↔ regular a b x ∨ regular b c x ∨ regular c a x := by
  have hn (t : Point) : 0 ≤ t ⬝ᵥ t := by
    by_cases h : t = 0
    · simp [h]
    exact (dot_pos h).le
  unfold minors tangent regular
  constructor
  · intro h
    by_contra! hz
    simp [hz.1,hz.2.1,hz.2.2] at h
  rintro (h|h|h)
  · exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (dot_pos h) (hn _)) (hn _)
  · exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (hn _) (dot_pos h)) (hn _)
  exact add_pos_of_nonneg_of_pos (add_nonneg (hn _) (hn _)) (dot_pos h)

lemma det_zero (h : planeRank a b c x) : tripleDet a b c x = 0 := by
  have aux {f g h : Scalar} (hp : planeRank f g h x) (hr : regular f g x) :
      tripleDet f g h x = 0 := by
    obtain ⟨s,t,he⟩ := coefficients hp hr
    rw [tripleDet,tangent,he,add_dotProduct,smul_dotProduct,smul_dotProduct,
      dot_self_cross,dot_cross_self,smul_zero,smul_zero,add_zero]
  rcases one_regular h with h₁|h₂|h₃
  · exact aux h h₁
  · rw [rotate_det]
    exact aux (rotate_plane h) h₂
  rw [rotate_det,rotate_det b]
  exact aux (rotate_plane (rotate_plane h)) h₃

lemma span_of_normal {u v w : Point} (hr : u ⨯₃ v ≠ 0) (h : w ⬝ᵥ (u ⨯₃ v) = 0) :
    ∃ r s : ℝ, w = r • u + s • v := by
  let N := u ⨯₃ v
  let q := N ⨯₃ w
  let d := N ⬝ᵥ N
  have hd : d ≠ 0 := dot_ne hr
  have he : N ⨯₃ q = -(d • w) := by
    change N ⨯₃ (N ⨯₃ w) = _
    rw [cross_cross_eq_smul_sub_smul',dotProduct_comm N w,h,zero_smul,zero_sub]
  have hh : N ⨯₃ q = (u ⬝ᵥ q) • v - (v ⬝ᵥ q) • u := cross_cross_eq_smul_sub_smul _ _ _
  refine ⟨d⁻¹ * (v ⬝ᵥ q),-(d⁻¹ * (u ⬝ᵥ q)),?_⟩
  calc
    w = d⁻¹ • (-(N ⨯₃ q)) := by rw [he,neg_neg,inv_smul_smul₀ hd]
    _ = _ := by rw [hh,neg_sub,smul_sub,smul_smul,smul_smul,neg_smul,sub_eq_add_neg]

lemma plane_iff : planeRank a b c x ↔ tripleDet a b c x = 0 ∧ 0 < minors a b c x := by
  have aux {f g h : Scalar} (hr : regular f g x) (he : tripleDet f g h x = 0) :
      planeRank f g h x := by
    obtain ⟨_,_,hh⟩ := span_of_normal hr he
    exact plane_of_regular hr hh
  refine ⟨fun h => ⟨det_zero h,positive_iff.mpr (one_regular h)⟩,?_⟩
  rintro ⟨he,hh⟩
  rcases positive_iff.mp hh with h₁|h₂|h₃
  · exact aux h₁ he
  · rw [rotate_det] at he
    exact rotate_plane (rotate_plane (aux h₂ he))
  rw [rotate_det,rotate_det b] at he
  exact rotate_plane (aux h₃ he)

lemma plane_congr (ha : a =ᶠ[𝓝 x] a') (hb : b =ᶠ[𝓝 x] b') (hc : c =ᶠ[𝓝 x] c') :
    planeRank a b c x ↔ planeRank a' b' c' x := by
  rw [planeRank,planeRank,grad_congr ha,grad_congr hb,grad_congr hc]

end Heat.Helmholtz.Taylor
