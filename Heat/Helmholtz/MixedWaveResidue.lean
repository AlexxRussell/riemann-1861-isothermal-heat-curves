module

public import Heat.Helmholtz.MixedWaveConstraint

@[expose] public section

/-! An explicit obstruction to a scalar coefficient, expressed by an analytic scalar. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

open BiWave (Stack stack slot stack_jet stack_lower normal peak)
open Parametric (Extended augmented SpacePlus sensor AvailablePlus)
open Module (finrank)
variable {Ω : Type} {p : Ω → Point} {x : Ω}

variable {D : Bundle p} {v : Extended Slot (Fin 5) → ℝ}

def residue (D : Bundle p) : Batch p :=
  D.W 0 2 * gram D.R D.B -
    (D.W 0 1 * (3 * D.W 1 0 - 2 * lap D.R) + 4 * (eta D - D.W 1 1) * gram D.R D.R)

lemma first_order (D : Bundle p) (x : Ω) (i) :
    2 * (hessian D x i ⬝ᵥ BiWave.normal D.R x) =
      readAt p x (D.W 1 0) * BiWave.normal D.R x i +
      readAt p x (D.W 0 1) * BiWave.normal D.B x i := by
  have he : 2 * ((fun j => d i (d j D.R)) ⬝ᵥ vector D.R) = d i (gram D.R D.R) := by
    simp only [gram,dotProduct,vector,d_sum,d_mul,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [D.speed,D.chart] at he
  have hh := congrArg (readAt p x) he
  simp only [dotProduct,vector,map_mul,map_add,map_sum,map_ofNat] at hh
  simp only [dotProduct,hessian,BiWave.normal]
  exact hh

lemma trace_hessian (D : Bundle p) (x : Ω) :
    ∑ i, hessian D x i i = readAt p x (lap D.R) := by
  rw [lap_sum,map_sum]
  rfl

lemma scalar_residue (h : ScalarMatrix (coefficient D x))
    (hN : BiWave.normal D.R x ⨯₃ BiWave.normal D.B x ≠ 0)
    (hw : readAt p x (D.W 0 1) ≠ 0) :
    readAt p x (D.W 0 2) ≠ 0 ∧ readAt p x (residue D) = 0 := by
  obtain ⟨hz,he⟩ := constraint h hN hw (first_order D x)
  refine ⟨hz,?_⟩
  rw [trace_hessian] at he
  simp only [residue,map_sub,map_add,map_mul,map_ofNat,read_gram,sub_eq_zero]
  exact he

end MixedWave

end Heat.Helmholtz.Rational
