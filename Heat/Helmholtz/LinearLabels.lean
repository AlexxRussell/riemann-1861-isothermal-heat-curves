module

public import Heat.Helmholtz.RegularLine

@[expose] public section

/-! Constant invertible relabelings transform the vertical jets by
congruence and powers of their Jacobian determinant. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


def mix (a b : Scalar) (r s : ℝ) : Scalar := fun y => r*a y + s*b y + 0

variable {a b : Scalar} {x : Point} {r s u v : ℝ}

lemma D_map (L : Point →ₗ[ℝ] Point) {F : Field3} (hf : AnalyticAt ℝ F x) (z : Point) :
    D z (L ∘ F) x = L (D z F x) := by
  let A := L.toContinuousLinearMap
  have he := A.hasFDerivAt.comp x hf.differentiableAt.hasFDerivAt
  exact congrArg (fun f : Point →L[ℝ] Point => f z) he.fderiv

namespace Submersion

lemma mix_a (h : Submersion a b x) (r s : ℝ) : AnalyticAt ℝ (mix a b r s) x :=
  anaAdd (anaAdd (anaMul analyticAt_const h.aa) (anaMul analyticAt_const h.ab)) analyticAt_const

lemma mix_g (h : Submersion a b x) (r s : ℝ) :
    gradient (mix a b r s) x = r • gradient a x + s • gradient b x :=
  grad_affine h.aa.differentiableAt h.ab.differentiableAt r s 0

lemma mix_l (h : Submersion a b x) (r s : ℝ) :
    laplacian (mix a b r s) x = r*laplacian a x + s*laplacian b x :=
  lap_affine h.aa.contDiffAt h.ab.contDiffAt r s 0

lemma mix_t (h : Submersion a b x) (r s u v : ℝ) :
    tangent (mix a b r s) (mix a b u v) x = (r*v-s*u) • tangent a b x := by
  rw [tangent,h.mix_g,h.mix_g,cross_change,tangent]

lemma mixed (h : Submersion a b x) (hn : r*v-s*u ≠ 0) :
    Submersion (mix a b r s) (mix a b u v) x :=
  ⟨h.mix_a _ _,h.mix_a _ _,
    (regular_transform (h.mix_g _ _) (h.mix_g _ _)).mpr ⟨hn,h.reg⟩⟩

lemma mix_G (h : Submersion a b x) (r s u v : ℝ) :
    gram (mix a b r s) (mix a b u v) x = gramAction r s u v (gram a b x) :=
  gram_transform (h.mix_g _ _) (h.mix_g _ _)

lemma mix_Z (h : Submersion a b x) (r s u v : ℝ) (L : Point →ₗ[ℝ] Point)
    {F G : Field3} (ha : AnalyticAt ℝ F x) (he : G =ᶠ[𝓝 x] L ∘ F) :
    Z (mix a b r s) (mix a b u v) G x = (r*v-s*u) • L (Z a b F x) := by
  change D (tangent _ _ _) _ _ = _
  rw [h.mix_t,D_vec_smul,D_congr _ he,D_map L ha]
  rfl

lemma mix_first (h : Submersion a b x) (r s u v : ℝ) :
    first (mix a b r s) (mix a b u v) x = (r*v-s*u) • gramAction r s u v (first a b x) :=
  h.mix_Z _ _ _ _ _ h.aG (h.near.mono fun _ hy => hy.mix_G _ _ _ _)

lemma mix_second (h : Submersion a b x) (r s u v : ℝ) :
    second (mix a b r s) (mix a b u v) x =
      (r*v-s*u) • (r*v-s*u) • gramAction r s u v (second a b x) :=
  h.mix_Z r s u v ((r*v-s*u) • gramAction r s u v)
    (anaFirst h.aa h.ab) (h.near.mono fun _ hy => hy.mix_first _ _ _ _)

lemma mix_wedge (h : Submersion a b x) (r s u v : ℝ)
    (hf : first a b x ≠ 0) (hw : wedge a b x = 0) :
    wedge (mix a b r s) (mix a b u v) x = 0 := by
  obtain ⟨k,hk⟩ := parallel hw hf
  simp only [wedge,h.mix_first,h.mix_second,hk,map_smul,LinearMap.smul_apply,cross_self,smul_zero]

lemma mix_variation (h : Submersion a b x) (hn : r*v-s*u ≠ 0)
    (hv : variation a b x ≠ 0) :
    variation (mix a b r s) (mix a b u v) x ≠ 0 := by
  intro he
  have hg : gram a b x ≠ 0 := fun hh => (gram_pos h.reg).ne' (by rw [hh]; rfl)
  rw [variation,h.mix_first,h.mix_G,map_smul] at he
  have he' := (smul_eq_zero.mp he).resolve_left hn
  obtain ⟨k,hk⟩ := parallel he' (fun hh => hg ((gramAction_inj hn) (hh.trans (map_zero _).symm)))
  have hc : first a b x = k • gram a b x := gramAction_inj hn (by rw [map_smul,hk])
  apply hv
  rw [variation,hc,map_smul,cross_self,smul_zero]

end Submersion

end Heat.Helmholtz.Fiber
