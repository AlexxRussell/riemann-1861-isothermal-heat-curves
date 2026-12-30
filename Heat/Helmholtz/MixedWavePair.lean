module

public import Heat.Helmholtz.MixedWaveMatrix

@[expose] public section

/-! The two highest arrays obey the coupled trace constraints. -/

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

def coefficient (D : Bundle p) (x : Ω) :=
  matrix (BiWave.normal D.R x) (BiWave.normal D.B x) (hessian D x)
    (readAt p x (D.W 0 1)) (readAt p x (eta D)-readAt p x (D.W 1 1))
    (readAt p x (D.W 0 2))

lemma coefficient_symm (D : Bundle p) (x : Ω) (i j) :
    coefficient D x i j = coefficient D x j i := matrix_symm (hessian_symm D x) i j

structure Regular (D : Bundle p) (x : Ω) : Prop where
  independent : BiWave.normal D.R x ⨯₃ BiWave.normal D.B x ≠ 0
  speed : readAt p x (D.W 0 1) ≠ 0
  coefficient : ¬ ScalarMatrix (MixedWave.coefficient D x)

lemma pair (h : v ∈ Space D x) (hr : Regular D x) :
    Coupled (BiWave.normal D.R x) (BiWave.normal D.B x) (coefficient D x)
      (readAt p x (D.W 0 1)) (tensor v) (top v) := by
  refine ⟨hr.speed,tensor_symm h,tensor_trace h,fun i j => ?_⟩
  rw [coefficient,matrix_pair ((tensor_symm h).third i j) (coupled h i j),transfer h]

lemma row_top (h : v ∈ Space D x) (i) (a : Fin 4) :
    v (.inl (i,value ⟨3,a⟩)) =
      one (BiWave.normal D.R x) (BiWave.normal D.B x) (top v) i a :=
  Probe.unique h
    (Lead.variable (u:=augmented (state D) (row D 4)) (.inl (i,value ⟨3,a⟩)))
    (profile₁ D x v i a)

lemma cube_zero (h : v ∈ Space D x) (hr : Regular D x)
    (hz : ∀ i j k l, tensor v i j k l = 0) (i j k) : cube v i j k = 0 := by
  apply mul_left_cancel₀ hr.speed
  rw [mul_zero,coupled h]
  simp only [dotProduct,hz,mul_zero,Finset.sum_const_zero]

end MixedWave

end Heat.Helmholtz.Rational
