module

public import Heat.Helmholtz.BiWaveRealize

@[expose] public section

/-! The shear has nonzero gradient for every valid seed. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace BiWave
open Null (germs)
open Parametric (Ends slopes SpaceAt eye Injects Budget Available)
open Module (finrank)
variable {N Y Z : Point} {i j k l m : Axis}

open Ray (Path atWord jet_word)
variable {Ω : Type} {p : Ω → Point} {x : Ω}
  {D : Bundle p} {v : Ends Slot → ℝ}

open Realize (Send Transfer)
open ConstantMode (Pair Local Distinct Guard)
open Line (evaluate)
variable {o : Point} {a b : germs o} {μ ν σ c t : ℝ}

open Fiber.Envelope (shear shear_ana)
variable {T : Slot → germs o} {y : Slot → ℝ}
  {I : Type} {s : I → Batch Seed.center} {φ : Transfer s o} {q : Seed}

lemma mix_gradient (a b : germs o) (t : ℝ) (hr : Guard a b) :
    (fun i => evaluate o (Line.grad (mix a b t) i)) ≠ 0 := by
  obtain ⟨A,ha,rfl⟩ := Null.rep a
  obtain ⟨B,hb,rfl⟩ := Null.rep b
  have hu := (ConstantMode.guard_at ha hb).mp hr
  have hh := Cylinder.shear_nonzero ha hb hu.1 t
  rw [show mix (Null.atPoint ha) (Null.atPoint hb) t =
    Null.atPoint (shear_ana ha hb t) from rfl,Line.grad_at]
  exact hh

lemma nonzero (q : Seed) : normal data.R q ≠ 0 :=
  mix_gradient q.left q.right q.k q.pair.regular

lemma full :
    ∃ L : Parametric.Menu (state data) 4, Parametric.Complete (state data) L (fun _ => True) := by
  obtain ⟨L,hL⟩ := menu data
  exact ⟨L,hL.weaken fun x _ => nonzero x⟩

end BiWave

end Heat.Helmholtz.Rational
