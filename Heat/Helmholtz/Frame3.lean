module

public import Heat.Helmholtz.Sheet

@[expose] public section

/-! A positively oriented orthonormal frame adapted to a unit vector. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {u v n : Point}

structure Frame3 (u v n : Point) : Prop where
  uu : u ⬝ᵥ u = 1
  vv : v ⬝ᵥ v = 1
  nn : n ⬝ᵥ n = 1
  uv : u ⬝ᵥ v = 0
  un : u ⬝ᵥ n = 0
  vn : v ⬝ᵥ n = 0
  oriented : u ⨯₃ v = n

lemma Frame3.make (hn : n ⬝ᵥ n = 1) (hu : u ⬝ᵥ u = 1) (he : u ⬝ᵥ n = 0) :
    Frame3 u (n ⨯₃ u) n := by
  have he' := (dotProduct_comm n u).trans he
  refine ⟨hu,?_,hn,dot_cross_self _ _,he,(dotProduct_comm _ _).trans (dot_self_cross _ _),?_⟩
  · rw [cross_dot_cross,hn,hu,he,one_mul,mul_zero,sub_zero]
  rw [cross_cross_eq_smul_sub_smul',hu,he',one_smul,zero_smul,sub_zero]

lemma Frame3.exists (hn : n ⬝ᵥ n = 1) : ∃ u v : Point, Frame3 u v n := by
  obtain ⟨i,hi⟩ : ∃ i : Fin 3, n ⨯₃ axis i ≠ 0 := by
    by_contra! h
    have h₀ := congrFun (h 1) 2
    have h₁ := congrFun (h 2) 0
    have h₂ := congrFun (h 0) 1
    simp [cross_apply,axis] at h₀ h₁ h₂
    simp [dot₃,h₀,h₁,h₂] at hn
  refine ⟨normalize (n ⨯₃ axis i),_,make hn (unit_normalize hi) ?_⟩
  rw [normalize,smul_dotProduct,dotProduct_comm _ n,dot_self_cross,smul_zero]

namespace Frame3
variable (h : Frame3 u v n)
include h

lemma nu : n ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans h.un

lemma nv : n ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans h.vn

lemma vu : v ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans h.uv

lemma split (X : Point) : X = (X ⬝ᵥ u) • u + (X ⬝ᵥ v) • v + (X ⬝ᵥ n) • n := by
  have hn : n ⬝ᵥ (u ⨯₃ v) ≠ 0 := by rw [h.oriented,h.nn]; exact one_ne_zero
  apply sub_eq_zero.mp
  apply perpendicular_triple hn <;>
    simp only [dotProduct_sub,dotProduct_add,dotProduct_smul,h.uu,h.vv,h.nn,h.uv,h.un,h.vn,h.nu,
      h.nv,h.vu,smul_eq_mul,dotProduct_comm X] <;> ring

lemma action (L : Point →ₗ[ℝ] Point) (X : Point) :
    L X = (X ⬝ᵥ u) • L u + (X ⬝ᵥ v) • L v + (X ⬝ᵥ n) • L n := by
  calc
    _ = L ((X ⬝ᵥ u) • u + (X ⬝ᵥ v) • v + (X ⬝ᵥ n) • n) := congrArg L (h.split X)
    _ = _ := by rw [map_add,map_add,map_smul,map_smul,map_smul]

lemma trace (L : Point →ₗ[ℝ] Point) :
    L (axis 0) 0 + L (axis 1) 1 + L (axis 2) 2 =
      L u ⬝ᵥ u + L v ⬝ᵥ v + L n ⬝ᵥ n := by
  rw [h.action L (axis 0),h.action L (axis 1),h.action L (axis 2)]
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,dotProduct_comm (axis _),dot_axis]
  simp only [dot₃]
  ring

end Frame3

end Heat.Helmholtz
