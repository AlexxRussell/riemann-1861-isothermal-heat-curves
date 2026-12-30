module

public import Heat.Helmholtz.MixedWaveShear

@[expose] public section

/-! Two vertical invariants would collapse the Gram wedge. -/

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

lemma all_along (h : δ (V (mix a b τ) b) (G (mix a b τ)) = 0)
    (hs : δ (V (mix a b τ) b) (dot (mix a b τ) b) = 0) :
    Singular.alongGram a b =
      δ (V a b) (G b) • Singular.column (-Null.const o τ) 1 := by
  rw [same] at h hs
  rw [speed_mix,Umbilic.walk_add,Umbilic.walk_add,Umbilic.walk_mul,Umbilic.walk_mul,Umbilic.walk_const,hs] at h
  rw [dot_mix,Umbilic.walk_add,Umbilic.walk_mul,Umbilic.walk_const] at hs
  funext i
  fin_cases i
  · change δ (V a b) (G a) = δ (V a b) (G b) * (-Null.const o τ * -Null.const o τ)
    linear_combination h - Null.const o τ * hs
  · change δ (V a b) (dot a b) = δ (V a b) (G b) * (-Null.const o τ * 1)
    linear_combination hs
  change δ (V a b) (G b) = δ (V a b) (G b) * (1 * 1)
  ring

lemma wedge_obstruction (hr : Guard a b) (h : δ (V (mix a b τ) b) (G (mix a b τ)) = 0)
    (hs : δ (V (mix a b τ) b) (dot (mix a b τ) b) = 0) : False := by
  have hf : δ (V a b) (-Null.const o τ) = 0 := by
    rw [←map_neg,Umbilic.walk_const]
  have hk : δ (V a b) 1 = 0 := Umbilic.walk_const _ 1
  apply hr.2
  rw [Ray.minor,Singular.secondGram,all_along h hs,transport_smul,
    Singular.column_fixed hf hk,smul_zero,add_zero]
  simp only [map_smul,LinearMap.smul_apply,cross_self,smul_zero,zero_dotProduct,map_zero]

end MixedWave

end Heat.Helmholtz.Rational
