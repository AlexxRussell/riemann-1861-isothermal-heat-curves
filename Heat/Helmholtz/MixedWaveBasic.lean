module

public import Heat.Helmholtz.MixedWaveSeed

@[expose] public section

/-! Vertical differentiation kills all prescribed profile coefficients. -/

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

open Umbilic (Vec transport_smul)
local notation "δ" => Umbilic.walk
local notation "V" => Singular.direction
local notation "G" => Umbilic.speed

lemma fixed (q : Seed) (l r) : δ (V q.r q.right) (q.W l r) = 0 := by
  have hl := Singular.direction_left q.r q.right
  have hr := Singular.direction_right q.r q.right
  rw [Umbilic.walk] at hl hr
  rw [Umbilic.walk,Singular.track_grad q.tracks,dotProduct_add,dotProduct_smul,dotProduct_smul]
  change q.W (l+1) r * (V q.r q.right ⬝ᵥ Line.grad q.r) +
    q.W l (r+1) * (V q.r q.right ⬝ᵥ Line.grad q.right) = 0
  rw [hl,hr,mul_zero,mul_zero,zero_add]

lemma lap_fixed (q : Seed) : δ (V q.r q.right) (Line.lap q.r) = 0 := by
  have he : Line.lap q.r = Null.const q.center (q.label 0) * q.r +
      Null.const q.center (q.k * (q.label 1 - q.label 0)) * q.right :=
    BiWave.drift q.pair q.k
  rw [he,Umbilic.walk_add,Umbilic.walk_mul,Umbilic.walk_mul,Umbilic.walk_const,
    Umbilic.walk_const,Singular.direction_left,Singular.direction_right]
  ring

lemma three_fixed (X : Vec o) : δ X 3 = 0 := by
  simpa only [map_ofNat] using Umbilic.walk_const X 3

lemma four_fixed (X : Vec o) : δ X 4 = 0 := by
  simpa only [map_ofNat] using Umbilic.walk_const X 4

lemma eta_fixed (q : Seed) : δ (V q.r q.right) (eta data q) = 0 := by
  change δ _ (Null.const q.center q.k * (Null.const q.center (q.label 1) -
    Null.const q.center (q.label 0))) = _
  simp only [Umbilic.walk_mul,Umbilic.walk_sub,Umbilic.walk_const]
  ring

lemma speed_fixed (q : Seed) : δ (V q.r q.right) (G q.r) = 0 :=
  q.speed.symm ▸ fixed q 0 0

end MixedWave

end Heat.Helmholtz.Rational
