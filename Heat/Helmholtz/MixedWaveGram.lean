module

public import Heat.Helmholtz.MixedWaveBochner

@[expose] public section

/-! Highest spatial terms in the speed equation. -/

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

def hessian (D : Bundle p) (x : Ω) (k l : Axis) :=
  readAt p x (d k (d l D.R))

lemma hessian_symm (D : Bundle p) (x : Ω) (k l) : hessian D x k l = hessian D x l k :=
  congrArg (readAt p x) (d_comm _ _ _)

lemma read_gram (f g : Batch p) (x : Ω) :
    readAt p x (gram f g) = BiWave.normal f x ⬝ᵥ BiWave.normal g x := by
  simp only [gram,vector,dotProduct,BiWave.normal,map_sum,map_mul]

lemma mixed (D : Bundle p) (x : Ω) (v : Ports → ℝ) (i j) :
    Face D x v (d i (d j (gram D.R D.B)))
      (BiWave.normal D.R x ⬝ᵥ cube v i j) := by
  simp only [gram,vector,dotProduct,d_sum,BiWave.normal]
  exact Lead.sum fun k => drop ((knownR D).lower k) ((knownB D).lower k) (third D x v i j k)

lemma pure (D : Bundle p) (x : Ω) (v : Ports → ℝ) (i j) :
    Face D x v (d i (d j (gram D.B D.B)))
      (2 * (BiWave.normal D.B x ⬝ᵥ cube v i j)) := by
  simp only [gram,vector,dotProduct,d_sum,BiWave.normal,Finset.mul_sum]
  apply Lead.sum
  intro k
  convert peak₂ ((knownB D).lower k) ((knownB D).lower k)
    (third D x v i j k) (third D x v i j k) using 1
  ring

lemma bend (h : v ∈ Space D x) (i j) :
    Face D x v (d i (d j (curvature D.R)))
      (2 * orth (hessian D x) (tensor v i j)) := by
  simp only [curvature,gram,vector,dotProduct,d_sum,orth,Finset.mul_sum]
  apply Lead.sum
  intro k
  apply Lead.sum
  intro l
  rw [hessian_symm D x k l,(tensor_symm h).third i j k l,hessian]
  convert peak₂ (((knownR D).lower k).lower l) (((knownR D).lower k).lower l)
    (fourth D x v i j l k) (fourth D x v i j l k) using 1
  ring

lemma knownCurvature (D : Bundle p) : Jet (state D) 1 (curvature D.R) :=
  Jet.sum fun k => ((knownR D).lower k).gram ((knownR D).lower k)

end MixedWave

end Heat.Helmholtz.Rational
