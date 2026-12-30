module

public import Heat.Helmholtz.Gauss

@[expose] public section

/-! The principal curvatures give a fixed axis direction for cylinders and
a scalar shape operator for spheres. Both cases obey the same radial law. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a p q k : Scalar} {x d : Point} {U V : Point → Point}

def AxisDir (d : Point) : Prop := d = 0 ∨ d ⬝ᵥ d = 1

structure Curved (a k : Scalar) (d x : Point) : Prop where
  sheet : Sheet a x
  axis : AxisDir d
  perpendicular : normalField a x ⬝ᵥ d = 0
  curvature : AnalyticAt ℝ k x
  regular : k x ≠ 0
  derivative : ∀ u, D u k x = -(k x ^ 2) * (normalField a x ⬝ᵥ u)
  shape_law : ∀ u, shape a x u =
    k x • (proj d u - (u ⬝ᵥ normalField a x) • normalField a x)

namespace Principal

variable (h : Principal a U V p q x)
include h

lemma axis_const : ∃ d : Point, ∀ᶠ y in 𝓝 x,
    (d = U y ∧ p y = 0) ∨ (d = V y ∧ q y = 0) := by
  by_cases hp : p x = 0
  · have hq : q x ≠ 0 := by simpa only [hp] using h.distinct.symm
    have h₀ : ∀ᶠ y in 𝓝 x, p y = 0 := by
      filter_upwards [h.near,h.small.ana.continuousAt.eventually_ne hq] with y hy hy'
      exact (mul_eq_zero.mp hy.gauss).resolve_right hy'
    have he : ∀ᶠ y in 𝓝 x, U y = U x := by
      apply constant_germ
      filter_upwards [h.near,h₀] with y hy hy'
      exact ⟨hy.left,fun u => by rw [hy.frame_deriv_U,hy',zero_mul,neg_zero,zero_smul]⟩
    exact ⟨U x,(he.and h₀).mono fun _ hy => Or.inl ⟨hy.1.symm,hy.2⟩⟩
  have h₀ : ∀ᶠ y in 𝓝 x, q y = 0 := by
    filter_upwards [h.near,h.large.ana.continuousAt.eventually_ne hp] with y hy hy'
    exact (mul_eq_zero.mp hy.gauss).resolve_left hy'
  have he : ∀ᶠ y in 𝓝 x, V y = V x := by
    apply constant_germ
    filter_upwards [h.near,h₀] with y hy hy'
    exact ⟨hy.right,fun u => by rw [hy.frame_deriv_V,hy',zero_mul,neg_zero,zero_smul]⟩
  exact ⟨V x,(he.and h₀).mono fun _ hy => Or.inr ⟨hy.1.symm,hy.2⟩⟩

lemma cylindrical (hd : (d = U x ∧ p x = 0) ∨ (d = V x ∧ q x = 0)) :
    Curved a (mean a) d x := by
  have hu := h.ortho
  have h₁ : d ⬝ᵥ d = 1 ∧ normalField a x ⬝ᵥ d = 0 := by
    rcases hd with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ⟨hu.uu,hu.nu⟩
    exact ⟨hu.vv,hu.nv⟩
  refine ⟨h.sheet,Or.inr h₁.1,h₁.2,h.sheet.mean_basic.ana,h.mean_ne,?_,?_⟩
  · intro u
    rw [h.sheet.eval h.sheet.mean_basic,h.sheet.mean_deriv,h.square_eq]
  intro u
  have he := hu.action (shape a x) u
  rw [h.frame.self_of_nhds.2.1,h.frame.self_of_nhds.2.2,h.sheet.shape_normal,smul_zero,
    add_zero] at he
  have hp : proj d u - (u ⬝ᵥ normalField a x) • normalField a x =
      ((u ⬝ᵥ U x) • U x + (u ⬝ᵥ V x) • V x) - (u ⬝ᵥ d) • d := by
    rw [proj,sub_right_comm,sub_eq_iff_eq_add.mpr (hu.split u)]
  rw [he,hp,h.mean_eq]
  rcases hd with ⟨rfl,hz⟩|⟨rfl,hz⟩ <;>
    rw [hz] <;> funext i <;>
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

theorem cylinder_patch : ∃ d, ∀ᶠ y in 𝓝 x, Curved a (mean a) d y := by
  obtain ⟨d,hd⟩ := h.axis_const
  exact ⟨d,(h.near.and hd).mono fun _ hy => hy.1.cylindrical hy.2⟩

end Principal

def halfMean (a : Scalar) (x : Point) := mean a x / 2

lemma Sheet.spherical (h : Sheet a x) (hg : gap a x = 0) (hm : mean a x ≠ 0) :
    Curved a (halfMean a) 0 x := by
  have hd : Depends a (halfMean a) x :=
    h.mean_basic.div (Depends.const a 2 x) (by norm_num)
  refine ⟨h,Or.inl rfl,dotProduct_zero _,hd.ana,div_ne_zero hm (by norm_num),?_,?_⟩
  · intro u
    rw [h.eval hd]
    unfold halfMean
    rw [D_div _ h.mean_basic.ana (b := fun _ => 2) analyticAt_const
      (by norm_num),h.mean_deriv,D_const]
    unfold gap at hg
    linear_combination -(normalField a x ⬝ᵥ u) * hg / 4
  intro u
  simp only [h.umbilic hg,halfMean,proj,smul_zero,sub_zero]

end Heat.Helmholtz
