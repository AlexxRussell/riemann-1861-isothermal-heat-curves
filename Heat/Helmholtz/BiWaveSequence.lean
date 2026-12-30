module

public import Heat.Helmholtz.BiWaveCharts
public import Heat.Helmholtz.ConstantGlobal

@[expose] public section

/-! Successive derivatives of the speed profile are given by the intrinsic scalar slope. -/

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

open ConstantMode (gate guardAt constants gaps)
open Parametric (field first_order)

open Parametric (Menu LineChart FirstOrder GeneratesGuarded Certifies)
variable {r : ℤ} {C : LineChart (state data) r 4}
  {P : Poly (FirstOrder Slot)} {L : Menu (state data) 4}

open Fibre (Shows)
variable {A B Z R Y : Scalar} {B₀ : Set Point}

def stages (R : Scalar) (j : ℕ) := (labelSlope R)^[j] (speedSq R)

lemma stages_succ (R : Scalar) (j : ℕ) :
    stages R (j+1) = labelSlope R (stages R j) :=
  Function.iterate_succ_apply' _ _ _

lemma stage_dep (h : Depends R (speedSq R) o)
    (ha : AnalyticAt ℝ R o) (hn : gradient R o ≠ 0) (j) :
    Depends R (stages R j) o := by
  induction j with
  | zero => exact h
  | succ j ih => rw [stages_succ];exact ih.slope ha hn

def seq (h : Depends R (speedSq R) o)
    (ha : AnalyticAt ℝ R o) (hn : gradient R o ≠ 0) (j : Fin 4) :=
  Null.atPoint (stage_dep h ha hn j.val).ana

lemma chain_step (h : Depends R Y o) (ha : AnalyticAt ℝ R o) (hn : gradient R o ≠ 0)
    (i : Fin 3) :
    Line.grad (Null.atPoint h.ana) i =
      Null.atPoint (h.slope ha hn).ana * Line.grad (Null.atPoint ha) i := by
  rw [Line.grad_at,Line.grad_at]
  apply (Null.eq_iff (anaCoord (anaGrad h.ana) i)
    ((h.slope ha hn).ana.mul (anaCoord (anaGrad ha) i))).mpr
  filter_upwards [h.grad_near ha hn] with y hy
  exact congrFun hy i

lemma actual_chain (h : Depends R (speedSq R) o)
    (ha : AnalyticAt ℝ R o) (hn : gradient R o ≠ 0) :
    Chain (Null.atPoint ha) (seq h ha hn) := by
  refine ⟨?_,fun j i => ?_⟩
  · rw [Umbilic.speed,Line.grad_at,Line.dot_pack]
    rfl
  change Line.grad (Null.atPoint (stage_dep h ha hn j.val).ana) i =
    Null.atPoint (stage_dep h ha hn (j.val+1)).ana * _
  rw [chain_step (stage_dep h ha hn j.val) ha hn]
  congr 1
  apply (Null.eq_iff _ _).mpr
  exact EventuallyEq.of_eq (stages_succ R j.val).symm

end BiWave

end Heat.Helmholtz.Rational
