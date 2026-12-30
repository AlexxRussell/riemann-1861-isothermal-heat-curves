module

public import Heat.Helmholtz.Codazzi

@[expose] public section

/-! Flatness of ambient space excludes two distinct nonzero curvatures of a
regular isoparametric surface in three dimensions. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a p q : Scalar} {x : Point} {U V : Point → Point}

lemma normal_component (h : Sheet a x) (hU : AnalyticAt ℝ U x)
    (hk : D (U x) (normalField a) x = p x • U x)
    (he : ∀ᶠ y in 𝓝 x, U y ⬝ᵥ normalField a y = 0) (u : Point) :
    D u U x ⬝ᵥ normalField a x = -(p x * (U x ⬝ᵥ u)) := by
  have hh := D_dot_const hU h.anaN he u
  rw [dotProduct_comm (U x),h.DN_symm u,hk,smul_dotProduct,smul_eq_mul] at hh
  exact eq_neg_of_add_eq_zero_left hh

namespace Principal
variable (h : Principal a U V p q x)
include h

lemma frame_deriv_U (u : Point) :
    D u U x = -(p x * (U x ⬝ᵥ u)) • normalField a x := by
  have hu := D_unit h.left (h.frame.mono fun _ hy => hy.1.uu) u
  have hn := normal_component h.sheet h.left h.eigU (h.frame.mono fun _ hy => hy.1.un) u
  have he := h.ortho.split (D u U x)
  rwa [hu,h.rotation_zero u,hn,zero_smul,zero_smul,zero_add,zero_add] at he

lemma frame_deriv_V (u : Point) :
    D u V x = -(q x * (V x ⬝ᵥ u)) • normalField a x := by
  have hv := D_unit h.right (h.frame.mono fun _ hy => hy.1.vv) u
  have hn := normal_component h.sheet h.right h.eigV (h.frame.mono fun _ hy => hy.1.vn) u
  have hu := D_dot_const h.right h.left (h.frame.mono fun _ hy => hy.1.vu) u
  rw [dotProduct_comm (V x),h.rotation_zero u,add_zero] at hu
  have he := h.ortho.split (D u V x)
  rwa [hu,hv,hn,zero_smul,zero_smul,zero_add,zero_add] at he

lemma transverse_U : D (V x) U x = 0 := by
  rw [h.frame_deriv_U, h.ortho.uv,mul_zero,neg_zero,zero_smul]

lemma transverse_V : D (U x) V x = 0 := by
  rw [h.frame_deriv_V, h.ortho.vu,mul_zero,neg_zero,zero_smul]

theorem gauss : p x * q x = 0 := by
  have he : adv U V =ᶠ[𝓝 x] fun _ => 0 := h.near.mono fun _ hy => hy.transverse_V
  have hf : (fun y => adv V V y + q y • normalField a y) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h.near] with y hy
    change D (V y) V y + q y • normalField a y = 0
    rw [hy.frame_deriv_V,hy.ortho.vv,mul_one,neg_smul,neg_add_cancel]
  have hb := bracket h.left h.right h.right
  rw [D_congr _ he,D_const,h.transverse_U,h.transverse_V,sub_zero,
    show D 0 V x = 0 from map_zero _,zero_sub,neg_eq_zero] at hb
  have hd := D_congr (U x) hf
  rw [D_add _ (anaAdv h.right h.right) (anaSmul h.small.ana h.sheet.anaN),hb,zero_add,
    D_smul _ h.small.ana h.sheet.anaN,D_const,h.sheet.eval h.small,h.ortho.nu,mul_zero,
    zero_smul,zero_add,h.eigU,smul_smul,mul_comm] at hd
  have hn : U x ≠ 0 := by intro he'; simpa [he'] using h.ortho.uu
  exact (smul_eq_zero.mp hd).resolve_right hn

lemma mean_eq : mean a x = p x + q x := by
  have he := h.sheet.frame_mean h.ortho
  rw [h.frame.self_of_nhds.2.1,h.frame.self_of_nhds.2.2,
    smul_dotProduct,smul_dotProduct,smul_eq_mul,smul_eq_mul,h.ortho.uu,h.ortho.vv,
    mul_one,mul_one] at he
  exact he

lemma mean_ne : mean a x ≠ 0 := by
  rw [h.mean_eq]
  rcases mul_eq_zero.mp h.gauss with hp|hq
  · simpa [hp] using h.distinct.symm
  simpa [hq] using h.distinct

lemma square_eq : spanSq a x = mean a x ^ 2 := by
  rw [h.sheet.frame_square h.ortho,h.frame.self_of_nhds.2.1,h.frame.self_of_nhds.2.2,h.mean_eq]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,h.ortho.uu,h.ortho.vv]
  linear_combination -2 * h.gauss

end Principal

end Heat.Helmholtz
