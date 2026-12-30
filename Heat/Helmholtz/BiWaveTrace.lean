module

public import Heat.Helmholtz.InputsMenu

@[expose] public section

/-! A symmetric trace-free real matrix whose rows are orthogonal to two independent directions vanishes. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace BiWave
open Null (germs)
open Parametric (Ends slopes SpaceAt eye Injects Budget Available)
open Module (finrank)
abbrev Axis := Fin 3
variable {N Y Z : Point} {i j k l m : Axis}

lemma multiple {v : Point} (h : N ⨯₃ Y ≠ 0) (hn : N ⬝ᵥ v = 0) (hy : Y ⬝ᵥ v = 0) :
    ∃ t : ℝ, v = t • (N ⨯₃ Y) := by
  apply Heat.Helmholtz.parallel _ h
  rw [cross_cross_eq_smul_sub_smul,hn,hy,zero_smul,zero_smul,sub_zero]

lemma matrix_zero {M : Axis → Point}
    (h : N ⨯₃ Y ≠ 0) (hs : ∀ i j, M i j = M j i)
    (hn : ∀ i, N ⬝ᵥ M i = 0) (hy : ∀ i, Y ⬝ᵥ M i = 0)
    (ht : ∑ i, M i i = 0) (i j : Axis) : M i j = 0 := by
  let Z := N ⨯₃ Y
  choose c hc using fun i => multiple h (hn i) (hy i)
  have he (i j) : M i j = c i * Z j := by rw [hc];rfl
  have hp : Z ⬝ᵥ Z ≠ 0 := mt dotProduct_self_eq_zero.mp h
  have hi : c i * (Z ⬝ᵥ Z) = (∑ j, M j j) * Z i := by
    rw [dotProduct,Finset.sum_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [←mul_assoc,←he,hs,he,he]
    ring
  rw [ht,zero_mul] at hi
  rw [he,(mul_eq_zero.mp hi).resolve_right hp,zero_mul]

end BiWave

end Heat.Helmholtz.Rational
