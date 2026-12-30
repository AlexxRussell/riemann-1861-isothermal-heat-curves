module

public import Heat.Helmholtz.MixedWaveProfile

@[expose] public section

/-! Equate the spatial and label Laplacians of the speed. -/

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

def curvature (f : Batch p) := ∑ k, gram (d k f) (d k f)

lemma bochner (f : Batch p) :
    lap (gram f f) = 2 * curvature f + 2 * gram (lap f) f := by
  rw [gram,dotProduct,lap_sum_apply,curvature]
  unfold gram
  simp only [dotProduct,vector,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  rw [lap_mul,lap_d,gram,dotProduct]
  simp only [vector,Finset.mul_sum]
  ring

lemma drift_gram (D : Bundle p) :
    gram (lap D.R) D.R =
      const p (D.label 0)*gram D.R D.R + eta D * gram D.R D.B := by
  rw [D.drift]
  simp only [gram,dotProduct,vector,d_add,d_mul,d_const,zero_mul,zero_add,
    d_sub,sub_zero,Finset.mul_sum,←Finset.sum_add_distrib,eta]
  apply Finset.sum_congr rfl
  intro k _
  ring

lemma identity (D : Bundle p) :
    2 * curvature D.R + 2 * (const p (D.label 0)*gram D.R D.R + eta D * gram D.R D.B) =
      D.W 1 0*lap D.R + D.W 0 1*lap D.B +
      D.W 2 0*gram D.R D.R + 2*D.W 1 1*gram D.R D.B + D.W 0 2*gram D.B D.B := by
  rw [←drift_gram,←bochner,D.speed,D.chart.lap,D.speed]

end MixedWave

end Heat.Helmholtz.Rational
