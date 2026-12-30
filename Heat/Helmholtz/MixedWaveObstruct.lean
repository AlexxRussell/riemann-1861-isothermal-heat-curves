module

public import Heat.Helmholtz.MixedWaveBasic

@[expose] public section

/-! The residual identity cannot persist on a regular rank-three chart. -/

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

lemma residue_value (q : Seed) :
    residue data q = q.W 0 2 * dot q.r q.right -
      (q.W 0 1 * (3 * q.W 1 0 - 2 * Line.lap q.r) +
        4 * (eta data q - q.W 1 1) * G q.r) := by
  simp only [residue,Pi.sub_apply,Pi.mul_apply,Pi.add_apply,Pi.ofNat_apply,gram_value]
  rfl

lemma vertical_residue (q : Seed) :
    δ (V q.r q.right) (residue data q) =
      q.W 0 2 * δ (V q.r q.right) (dot q.r q.right) := by
  rw [residue_value]
  simp only [Umbilic.walk_sub,Umbilic.walk_add,Umbilic.walk_mul,Singular.walk_two,
    three_fixed,four_fixed,eta_fixed,lap_fixed,speed_fixed,fixed]
  ring

lemma obstruct (q : Seed) (hz : evaluate q.center (q.W 0 2) ≠ 0) :
    residue data q ≠ 0 := by
  intro he
  have hh := vertical_residue q
  rw [he,Umbilic.walk_zero] at hh
  have hu : q.W 0 2 ≠ 0 := fun h => hz (by rw [h,map_zero])
  exact wedge_obstruction q.pair.regular (speed_fixed q) ((mul_eq_zero.mp hh.symm).resolve_left hu)

lemma independent (q : Seed) : BiWave.normal data.R q ⨯₃ BiWave.normal data.B q ≠ 0 := by
  have h : ∀ (o : Point) (a b : germs o) (τ : ℝ), Guard a b →
      (fun i => evaluate o (Line.grad (mix a b τ) i)) ⨯₃ (fun i => evaluate o (Line.grad b i)) ≠ 0 := by
    intro o a b t hr
    obtain ⟨A,ha,rfl⟩ := Null.rep a
    obtain ⟨B,hb,rfl⟩ := Null.rep b
    have hh := ((ConstantMode.guard_at ha hb).mp hr).1
    rw [show mix (Null.atPoint ha) (Null.atPoint hb) t =
      Null.atPoint (Fiber.Envelope.shear_ana ha hb t) from rfl,Line.grad_at,Line.grad_at]
    exact (Cylinder.regular_shear ha hb t).mpr hh
  exact h _ _ _ _ q.pair.regular

lemma scalar_forces (q : Seed) (h : ScalarMatrix (coefficient data q)) :
    residue data q ≠ 0 ∧ evaluate q.center (residue data q) = 0 := by
  obtain ⟨hz,he⟩ := scalar_residue h (independent q) q.independent
  exact ⟨obstruct q hz,he⟩

end MixedWave

end Heat.Helmholtz.Rational
