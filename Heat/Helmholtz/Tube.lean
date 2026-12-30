module

public import Heat.Helmholtz.Helical

@[expose] public section

/-! A full circular tube through each point of the screw axis in an open
domain. Orbits in this tube transport all values from its middle disk. -/

noncomputable section
namespace Heat.Helmholtz.Cyl
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {x o u v w : Point} {q h r θ z R : ℝ} {B : Set Point} {f : Scalar}

def Tube (B : Set Point) (x u v w : Point) (R : ℝ) : Prop :=
  ∀ z ∈ Ioo (-R) R, ∀ r ∈ Ioo (-R) R, ∀ θ : ℝ, rim (x + z • w) u v r θ ∈ B

lemma unit_norm (hu : u ⬝ᵥ u = 1) : ‖u‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs]
  apply le_of_sq_le_sq _ zero_le_one
  rw [sq_abs]
  simp only [dot₃] at hu
  have h₀ : (u 0)^2 ≤ 1^2 := by nlinarith [sq_nonneg (u 1),sq_nonneg (u 2)]
  have h₁ : (u 1)^2 ≤ 1^2 := by nlinarith [sq_nonneg (u 0),sq_nonneg (u 2)]
  have h₂ : (u 2)^2 ≤ 1^2 := by nlinarith [sq_nonneg (u 0),sq_nonneg (u 1)]
  fin_cases i
  · exact h₀
  · exact h₁
  exact h₂

lemma tube_exists (F : Frame3 u v w) (ho : IsOpen B) (hx : x ∈ B) :
    ∃ R > 0, Tube B x u v w R := by
  obtain ⟨δ,hδ,hi⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hx)
  refine ⟨δ/2,by positivity,fun z hz r hr θ => hi ?_⟩
  rw [Metric.mem_ball,dist_eq_norm,rim,show
      x + z • w + r • ray u v θ - x = z • w + r • ray u v θ by abel]
  apply (norm_add_le _ _).trans_lt
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
  have bound {s : ℝ} {t : Point} (hs : s ∈ Ioo (-(δ/2)) (δ/2)) (ht : t ⬝ᵥ t = 1) :
      |s| * ‖t‖ < δ/2 :=
    lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (unit_norm ht)) (abs_lt.mpr hs)
  linarith only [bound hz F.nn,bound hr (ray_frame F θ).uu]

lemma Tube.mid (ht : Tube B x u v w R) (hR : 0 < R) (hr : r ∈ Ioo (-R) R) (θ : ℝ) :
    rim x u v r θ ∈ B := by
  simpa using ht 0 ⟨neg_lt_zero.mpr hR,hR⟩ r hr θ

lemma Tube.transport (ht : Tube B (o + h • w) u v w R) (F : Frame3 u v w) (hR : 0 < R)
    (hk : (Generator.screw o w q).Invariant B f) (hq : q ≠ 0)
    (hz : z ∈ Ioo (-R) R) (hr : r ∈ Ioo (-R) R) (θ : ℝ) :
    f (rim (o + h • w + z • w) u v r θ) =
      value (o + h • w) u v f r (θ-z/q) := by
  let J := (fun t : ℝ => t*q) ⁻¹' Ioo (-R) R
  have ho : IsOpen J := isOpen_Ioo.preimage (continuous_id.mul continuous_const)
  have hc : Convex ℝ J := by
    intro a ha b hb s t hs ht he
    change (s • a + t • b) * q ∈ Ioo (-R) R
    rw [add_mul,smul_mul_assoc,smul_mul_assoc]
    exact convex_Ioo _ _ ha hb hs ht he
  have he (t : ℝ) : o + (h+t*q) • w = o + h • w + (t*q) • w := by rw [add_smul,add_assoc]
  have hm : MapsTo ((Generator.screw o w q).orbit
      (rim (o+h • w) u v r (θ-z/q))) J B := by
    intro t h'
    rw [rim_orbit F,he]
    exact ht (t*q) h' r hr _
  have h₀ : (0:ℝ) ∈ J := by change 0 * q ∈ Ioo (-R) R; rw [zero_mul]; exact ⟨neg_lt_zero.mpr hR,hR⟩
  have h₁ : z/q ∈ J := by change z/q*q ∈ Ioo (-R) R; rwa [div_mul_cancel₀ _ hq]
  have hh := hk _ (ht.mid hR hr (θ-z/q)) J ho hc.isPreconnected h₀ hm _ h₁
  rw [rim_orbit F,he,div_mul_cancel₀ _ hq,sub_add_cancel] at hh
  exact hh

end Heat.Helmholtz.Cyl
