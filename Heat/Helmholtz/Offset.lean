module

public import Heat.Helmholtz.Curved

@[expose] public section

/-! Integration of the radial shape law. For a sphere the offset vector is
the centre. For a cylinder it is the foot of the perpendicular from zero
to the axis. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a k : Scalar} {d x u v : Point}

lemma proj_add (d u v : Point) : proj d (u + v) = proj d u + proj d v := by
  rw [proj,proj,proj,add_dotProduct,add_smul,sub_add_sub_comm]

lemma proj_sub (d u v : Point) : proj d (u - v) = proj d u - proj d v := by
  rw [proj,proj,proj,sub_dotProduct,sub_smul]
  abel

lemma proj_smul (d u : Point) (r : ℝ) : proj d (r • u) = r • proj d u := by
  rw [proj,proj,smul_dotProduct,smul_eq_mul,mul_smul,smul_sub]

lemma proj_perp (hd : AxisDir d) (u : Point) : proj d u ⬝ᵥ d = 0 := by
  rcases hd with rfl|hd
  · exact dotProduct_zero _
  rw [proj,sub_dotProduct,smul_dotProduct,hd,smul_eq_mul,mul_one,sub_self]

lemma proj_of_perp (h : u ⬝ᵥ d = 0) : proj d u = u := by
  rw [proj,h,zero_smul,sub_zero]

lemma proj_self (hd : AxisDir d) (u : Point) : proj d (proj d u) = proj d u :=
  proj_of_perp (proj_perp hd u)

lemma proj_dot (d u v : Point) : proj d u ⬝ᵥ v = u ⬝ᵥ proj d v := by
  rw [proj,proj,sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,
    dotProduct_comm d v,smul_eq_mul,smul_eq_mul,mul_comm]

lemma anaProj (d x : Point) : AnalyticAt ℝ (proj d) x :=
  anaSub analyticAt_id (anaSmul (anaDot analyticAt_id analyticAt_const) analyticAt_const)

lemma D_proj (u d x : Point) : D u (proj d) x = proj d u := by
  have hi : AnalyticAt ℝ (fun x : Point => x) x := analyticAt_id
  have hd : AnalyticAt ℝ (fun _ : Point => d) x := analyticAt_const
  unfold proj
  rw [D_sub u hi (anaSmul (anaDot hi hd) hd),D_id,D_smul u (anaDot hi hd) hd,D_dot u hi hd,
    D_const,D_id,dotProduct_zero,add_zero,smul_zero,add_zero]

def offset (a k : Scalar) (d x : Point) :=
  proj d x - (k x)⁻¹ • normalField a x

lemma Curved.offset_analytic (h : Curved a k d x) : AnalyticAt ℝ (offset a k d) x :=
  anaSub (anaProj d x) (anaSmul (anaInv h.curvature h.regular) h.sheet.anaN)

lemma Curved.offset_perp (h : Curved a k d x) : offset a k d x ⬝ᵥ d = 0 := by
  rw [offset,sub_dotProduct,proj_perp h.axis,smul_dotProduct,h.perpendicular,smul_zero,sub_zero]

lemma Curved.fixed (h : Curved a k d x) (u : Point) : D u (offset a k d) x = 0 := by
  have hd := anaInv h.curvature h.regular
  have hs : D u (normalField a) x =
      k x • (proj d u - (u ⬝ᵥ normalField a x) • normalField a x) := h.shape_law u
  have he : D u (fun y => (k y)⁻¹) x = u ⬝ᵥ normalField a x := by
    rw [D_inv u h.curvature h.regular,h.derivative,dotProduct_comm _ u]
    have hk := h.regular
    field_simp
  unfold offset
  rw [D_sub u (anaProj _ _) (anaSmul hd h.sheet.anaN),D_proj,D_smul u hd h.sheet.anaN,
    he,hs,inv_smul_smul₀ h.regular]
  abel

theorem curved_germ (h : ∀ᶠ y in 𝓝 x, Curved a k d y) :
    ∃ o : Point, AxisDir d ∧ ∀ᶠ y in 𝓝 x, ∃ r : ℝ, gradient a y = r • proj d (y-o) := by
  let o := offset a k d x
  have hh := h.self_of_nhds
  have he : ∀ᶠ y in 𝓝 x, offset a k d y = o :=
    constant_germ (h.mono fun _ hy => ⟨hy.offset_analytic,hy.fixed⟩)
  refine ⟨o,hh.axis,?_⟩
  filter_upwards [h,he] with y hy hy'
  have hp : proj d o = o := proj_of_perp hh.offset_perp
  refine ⟨speed a y * k y, ?_⟩
  rw [proj_sub,hp,← hy',offset,sub_sub_cancel,mul_smul,
    smul_inv_smul₀ hy.regular,← hy.sheet.grad]

lemma planar_germ (h : Sheet a x) (hg : ∀ᶠ y in 𝓝 x, gap a y = 0)
    (hm : ∀ᶠ y in 𝓝 x, mean a y = 0) :
    ∃ v : Point, v ⬝ᵥ v = 1 ∧ ∀ᶠ y in 𝓝 x, ∃ r : ℝ, gradient a y = r • v := by
  have he : ∀ᶠ y in 𝓝 x, normalField a y = normalField a x := by
    apply constant_germ
    filter_upwards [h.near,hg,hm] with y hy hg' hm'
    refine ⟨hy.anaN,fun u => ?_⟩
    rw [← shape_apply,hy.umbilic hg',hm',zero_div,zero_smul]
  exact ⟨normalField a x,h.unit,(h.near.and he).mono fun _ hy =>
    ⟨_,by rw [← hy.2]; exact hy.1.grad⟩⟩

end Heat.Helmholtz
