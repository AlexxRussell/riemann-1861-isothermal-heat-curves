module

public import Heat.Helmholtz.MixedWaveResidue
public import Heat.Helmholtz.BiWaveGlobal

@[expose] public section

/-! Speed and mixed Gram entry under a constant shear. -/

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

open Realize (Send Transfer)
open ConstantMode (Pair Local Distinct Guard)
open Line (evaluate)
open Null (germs)
open BiWave (mix)
variable {o : Point} {a b u : germs o} {μ ν σ c τ : ℝ}

open Umbilic (Vec grad_add grad_mul grad_const walk_zero walk_add walk_mul walk_const
  walk_sub transport_smul)
local notation "δ" => Umbilic.walk
local notation "V" => Singular.direction
local notation "G" => Umbilic.speed

lemma mix_grad (a b : germs o) (τ : ℝ) :
    Line.grad (mix a b τ) = Line.grad a + Null.const o τ • Line.grad b := by
  rw [mix,grad_add,grad_mul,grad_const,smul_zero,zero_add]

lemma same (a b : germs o) (τ : ℝ) : V (mix a b τ) b = V a b := by
  rw [Singular.direction,mix_grad,map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,
    cross_self,smul_zero,add_zero]
  rfl

def dot (a b : germs o) := Line.grad a ⬝ᵥ Line.grad b

lemma dot_mix (a b : germs o) (τ : ℝ) :
    dot (mix a b τ) b = dot a b + Null.const o τ * G b := by
  rw [dot,mix_grad,add_dotProduct,smul_dotProduct,smul_eq_mul]
  rfl

lemma speed_mix (a b : germs o) (τ : ℝ) :
    G (mix a b τ) =
      G a + Null.const o τ * dot a b + Null.const o τ * dot (mix a b τ) b := by
  unfold Umbilic.speed dot
  rw [mix_grad,dotProduct_add,dotProduct_smul,add_dotProduct,smul_dotProduct,
    dotProduct_comm (Line.grad b) (Line.grad a)]
  rfl

end MixedWave

end Heat.Helmholtz.Rational
