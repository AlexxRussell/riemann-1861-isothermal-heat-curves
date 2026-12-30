module

public import Heat.Helmholtz.Principal

@[expose] public section

/-! The Codazzi identity in a principal frame, derived by commuting ordinary
second derivatives. Basic principal curvatures force zero tangential rotation. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a p q : Scalar} {x u : Point} {U V N : Point → Point}

lemma D_vec_sub (u v : Point) (f : Point → Point) (x : Point) :
    D (u-v) f x = D u f x - D v f x := map_sub _ _ _

lemma bracket (hU : AnalyticAt ℝ U x) (hV : AnalyticAt ℝ V x) (hN : AnalyticAt ℝ N x) :
    D (V x) (adv U N) x - D (U x) (adv V N) x =
      D (D (V x) U x - D (U x) V x) N x := by
  rw [D_adv_comm _ hU hN,D_adv_comm _ hV hN,D_comm (V x) (U x) hN,
    add_sub_add_right_eq_sub,D_vec_sub]

lemma eig_codazzi (h : Sheet a x) (hU : AnalyticAt ℝ U x) (hV : AnalyticAt ℝ V x)
    (hp : Depends a p x) (hq : Depends a q x)
    (hu : ∀ᶠ y in 𝓝 x, shape a y (U y) = p y • U y)
    (hv : ∀ᶠ y in 𝓝 x, shape a y (V y) = q y • V y)
    (h₁ : U x ⬝ᵥ V x = 0) (h₂ : normalField a x ⬝ᵥ U x = 0) (hn : p x ≠ q x) :
    D (V x) U x ⬝ᵥ V x = 0 := by
  have he : adv U (normalField a) =ᶠ[𝓝 x] fun y => p y • U y := hu
  have hf : adv V (normalField a) =ᶠ[𝓝 x] fun y => q y • V y := hv
  have hd := bracket hU hV h.anaN
  rw [D_congr _ he,D_congr _ hf,D_smul _ hp.ana hU,D_smul _ hq.ana hV] at hd
  have hk := congrArg (fun z : Point => z ⬝ᵥ V x) hd
  have hv' : D (V x) (normalField a) x = q x • V x := hv.self_of_nhds
  have hq' : D (U x) q x = 0 := by rw [h.eval hq,h₂,mul_zero]
  rw [h.DN_symm _ (V x),hv',hq'] at hk
  simp only [sub_dotProduct,add_dotProduct,smul_dotProduct,dotProduct_sub,
    smul_eq_mul,h₁,dotProduct_comm (V x)] at hk
  exact (mul_eq_zero.mp (show (p x - q x) * (D (V x) U x ⬝ᵥ V x) = 0 by
    linear_combination hk)).resolve_left (sub_ne_zero.mpr hn)

lemma D_dot_const {r : ℝ} (hu : AnalyticAt ℝ U x) (hv : AnalyticAt ℝ V x)
    (h : ∀ᶠ y in 𝓝 x, U y ⬝ᵥ V y = r) (u : Point) :
    D u U x ⬝ᵥ V x + U x ⬝ᵥ D u V x = 0 := by
  have hh := D_congr u (show (fun y => U y ⬝ᵥ V y) =ᶠ[𝓝 x] fun _ => r from h)
  rwa [D_dot u hu hv,D_const] at hh

lemma D_unit (hu : AnalyticAt ℝ U x) (h : ∀ᶠ y in 𝓝 x, U y ⬝ᵥ U y = 1) (u : Point) :
    D u U x ⬝ᵥ U x = 0 := by
  have hh := D_dot_const hu hu h u
  rw [dotProduct_comm (U x)] at hh
  exact add_self_eq_zero.mp hh

namespace Principal
variable (h : Principal a U V p q x)
include h

lemma ortho : Frame3 (U x) (V x) (normalField a x) := h.frame.self_of_nhds.1

lemma eigU : D (U x) (normalField a) x = p x • U x := h.frame.self_of_nhds.2.1

lemma eigV : D (V x) (normalField a) x = q x • V x := h.frame.self_of_nhds.2.2

lemma along_V : D (V x) U x ⬝ᵥ V x = 0 :=
  eig_codazzi h.sheet h.left h.right h.large h.small
    (h.frame.mono fun _ hy => hy.2.1) (h.frame.mono fun _ hy => hy.2.2)
    h.ortho.uv h.ortho.nu h.distinct

lemma along_U : D (U x) U x ⬝ᵥ V x = 0 := by
  have h₁ := eig_codazzi h.sheet h.right h.left h.small h.large
    (h.frame.mono fun _ hy => hy.2.2) (h.frame.mono fun _ hy => hy.2.1)
    h.ortho.vu h.ortho.nv h.distinct.symm
  have h₂ := D_dot_const h.left h.right (h.frame.mono fun _ hy => hy.1.uv) (U x)
  rwa [dotProduct_comm (U x),h₁,add_zero] at h₂

lemma along_N : D (normalField a x) U x ⬝ᵥ V x = 0 := by
  have he : adv U (normalField a) =ᶠ[𝓝 x] fun y => p y • U y :=
    h.frame.mono fun _ hy => hy.2.1
  have hf : adv (normalField a) (normalField a) =ᶠ[𝓝 x] fun _ => 0 :=
    h.sheet.near.mono fun _ hy => hy.geodesic
  have hd := bracket h.left h.sheet.anaN h.sheet.anaN
  rw [D_congr _ he,D_congr _ hf,D_smul _ h.large.ana h.left,D_const,sub_zero] at hd
  have hk := congrArg (fun z : Point => z ⬝ᵥ V x) hd
  rw [h.sheet.DN_symm _ (V x),h.eigV,h.eigU] at hk
  simp only [add_dotProduct,smul_dotProduct,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,h.ortho.uv,h.ortho.vu,dotProduct_comm (V x)] at hk
  exact (mul_eq_zero.mp (show (p x - q x) * (D (normalField a x) U x ⬝ᵥ V x) = 0 by
    linear_combination hk)).resolve_left (sub_ne_zero.mpr h.distinct)

lemma rotation_zero (u : Point) : D u U x ⬝ᵥ V x = 0 := by
  have he : D u U x = (u ⬝ᵥ U x) • D (U x) U x + (u ⬝ᵥ V x) • D (V x) U x +
      (u ⬝ᵥ normalField a x) • D (normalField a x) U x :=
    h.ortho.action (fderiv ℝ U x).toLinearMap u
  rw [he,add_dotProduct,add_dotProduct,smul_dotProduct,smul_dotProduct,smul_dotProduct,
    h.along_U,h.along_V,h.along_N,smul_zero,smul_zero,smul_zero,zero_add,zero_add]

end Principal

end Heat.Helmholtz
