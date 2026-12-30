module

public import Heat.Helmholtz.Frame3

@[expose] public section

/-! The shape operator in a tangent frame.  We use its characteristic
identity only on the two-dimensional horizontal plane. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a : Scalar} {x u v : Point}

def shape (a : Scalar) (x : Point) : Point →ₗ[ℝ] Point :=
  (fderiv ℝ (normalField a) x).toLinearMap

lemma shape_apply (a : Scalar) (x u : Point) :
    shape a x u = D u (normalField a) x := rfl

def proj (n u : Point) := u - (u ⬝ᵥ n) • n

def gap (a : Scalar) (x : Point) := 2 * spanSq a x - mean a x * mean a x

namespace Sheet
variable (h : Sheet a x)
include h

lemma shape_perp (v : Point) : shape a x v ⬝ᵥ normalField a x = 0 := h.DN_perp v

lemma shape_normal : shape a x (normalField a x) = 0 := h.geodesic

lemma shape_symm (u v : Point) : shape a x u ⬝ᵥ v = shape a x v ⬝ᵥ u :=
  h.DN_symm u v

lemma gap_basic : Depends a (gap a) x :=
  ((Depends.const a 2 x).mul h.span_basic).sub (h.mean_basic.mul h.mean_basic)

lemma frame_mean (F : Frame3 u v (normalField a x)) :
    mean a x = shape a x u ⬝ᵥ u + shape a x v ⬝ᵥ v := by
  have hh := F.trace (shape a x)
  rw [h.shape_normal,zero_dotProduct,add_zero] at hh
  exact hh

lemma frame_square (F : Frame3 u v (normalField a x)) :
    spanSq a x = shape a x u ⬝ᵥ shape a x u + shape a x v ⬝ᵥ shape a x v := by
  have hh := F.trace ((shape a x).comp (shape a x))
  simp only [LinearMap.comp_apply,h.shape_normal,map_zero,zero_dotProduct,add_zero] at hh
  rw [h.shape_symm _ u,h.shape_symm _ v] at hh
  exact hh

lemma frame_coefficients (F : Frame3 u v (normalField a x)) :
    ∃ r s t : ℝ, shape a x u = r • u + s • v ∧ shape a x v = s • u + t • v ∧
      mean a x = r + t ∧ spanSq a x = r^2 + 2*s^2 + t^2 := by
  let r := shape a x u ⬝ᵥ u
  let s := shape a x u ⬝ᵥ v
  let t := shape a x v ⬝ᵥ v
  have hu : shape a x u = r • u + s • v := by
    simpa only [h.shape_perp,zero_smul,add_zero] using F.split (shape a x u)
  have hv : shape a x v = s • u + t • v := by
    simpa only [h.shape_perp,zero_smul,add_zero,h.shape_symm v u] using F.split (shape a x v)
  refine ⟨r,s,t,hu,hv,h.frame_mean F,?_⟩
  rw [h.frame_square F,hu,hv]
  simp only [dotProduct_add,add_dotProduct,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,F.uu,F.vv,F.uv,F.vu]
  ring

lemma gap_nonneg : 0 ≤ gap a x := by
  obtain ⟨_,_,F⟩ := Frame3.exists h.unit
  obtain ⟨r,s,t,_,_,hm,hs⟩ := h.frame_coefficients F
  rw [gap,hm,hs]
  nlinarith [sq_nonneg (r-t),sq_nonneg s]

lemma umbilic (hg : gap a x = 0) (w : Point) :
    shape a x w = (mean a x / 2) • proj (normalField a x) w := by
  obtain ⟨u,v,F⟩ := Frame3.exists h.unit
  obtain ⟨r,s,t,hu,hv,hm,hs⟩ := h.frame_coefficients F
  rw [gap,hm,hs] at hg
  have hr : r = t := by nlinarith [sq_nonneg s]
  have hz : s = 0 := by rw [hr] at hg; nlinarith
  have hp : proj (normalField a x) w = (w ⬝ᵥ u) • u + (w ⬝ᵥ v) • v :=
    sub_eq_iff_eq_add.mpr (F.split w)
  rw [F.action (shape a x) w,hu,hv,h.shape_normal,hp,hm,hr,hz]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,Pi.zero_apply]
  ring

lemma characteristic (w : Point) :
    shape a x (shape a x w) = mean a x • shape a x w -
      ((mean a x ^ 2 - spanSq a x) / 2) • proj (normalField a x) w := by
  obtain ⟨u,v,F⟩ := Frame3.exists h.unit
  obtain ⟨r,s,t,hu,hv,hm,hs⟩ := h.frame_coefficients F
  have hp : proj (normalField a x) w = (w ⬝ᵥ u) • u + (w ⬝ᵥ v) • v :=
    sub_eq_iff_eq_add.mpr (F.split w)
  rw [F.action (shape a x) w,hu,hv,h.shape_normal,hp,hm,hs]
  simp only [map_add,map_smul,map_zero,hu,hv]
  funext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,Pi.zero_apply]
  ring

lemma frame_second (F : Frame3 u v (normalField a x)) {p : ℝ} (hp : shape a x u = p • u) :
    shape a x v = (mean a x - p) • v := by
  have he := F.split (shape a x v)
  have hm := h.frame_mean F
  rw [hp,smul_dotProduct,F.uu,smul_eq_mul,mul_one] at hm
  rw [h.shape_symm v u,hp,smul_dotProduct,F.uv,smul_zero,zero_smul,zero_add,
    h.shape_perp,zero_smul,add_zero] at he
  rw [hm,add_sub_cancel_left]
  exact he

end Sheet

end Heat.Helmholtz
