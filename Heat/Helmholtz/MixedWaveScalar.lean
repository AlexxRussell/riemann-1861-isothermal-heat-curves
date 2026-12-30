module

public import Heat.Helmholtz.MixedWaveBudget

@[expose] public section

/-! The trace and the gradient column of a scalar principal matrix. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

variable {H : Axis → Point} {w e z a c : ℝ}

lemma matrix_trace (h : ∀ i j, matrix N P H w e z i j = if i=j then c else 0) :
    w * (∑ i, H i i) + e * (N ⬝ᵥ N) - z * (N ⬝ᵥ P) = 3*c := by
  have hh := congrArg (fun f : Axis → ℝ => ∑ i, f i) (funext fun i => h i i)
  simp only [ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at hh
  rw [←hh]
  simp only [dotProduct,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [matrix]
  ring

lemma matrix_column (h : ∀ i j, matrix N P H w e z i j = if i=j then c else 0)
    (hH : ∀ i, 2 * (H i ⬝ᵥ N) = a * N i + w * P i) (i) :
    (w*a + 2*e*(N ⬝ᵥ N) - z*(N ⬝ᵥ P) - 2*c)*N i +
    (w*w - z*(N ⬝ᵥ N))*P i = 0 := by
  have hh : matrix N P H w e z i ⬝ᵥ N = c*N i := by
    simp only [dotProduct,h,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  have hk : w*(H i ⬝ᵥ N) + e*N i*(N ⬝ᵥ N) -
      (z/2)*(N i*(N ⬝ᵥ P) + P i*(N ⬝ᵥ N)) = c*N i := by
    rw [←hh]
    simp only [dotProduct,Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [matrix]
    ring
  linear_combination 2 * hk - w * hH i

end MixedWave

end Heat.Helmholtz.Rational
