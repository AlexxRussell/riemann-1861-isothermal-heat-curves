module

public import Heat.Helmholtz.BiWaveSequence

@[expose] public section

/-! One explicit field of representatives describes all fourth-jet states of a fixed pair. -/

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

def traceD : ∀ n, Scalar → Path n → Scalar
  | 0,R,_ => R
  | n+1,R,w => traceD n (Helmholtz.D (axis (w 0)) R) (Fin.tail w)

lemma trace_shows {f : Batch p} (h : Shows A (f x)) {n} (w : Path n) :
    Shows (traceD n A w) (atWord n f w x) := by
  induction n generalizing f A with
  | zero => exact h
  | succ n ih => exact ih (f:=d (w 0) f) (h.step _) _

def display (A B : Scalar) (μ ν σ c t : ℝ) : Slot → Scalar :=
  let R := shear A B t
  Sum.elim (fun i _ => ![μ,ν,σ,c,t,(t*(ν-μ))⁻¹] i)
    (Sum.elim (fun j : Stack 4 => traceD _ R j.2)
      (fun j => stages R j.val))

def create (ha : AnalyticAt ℝ A o) (hb : AnalyticAt ℝ B o)
    (h : Pair μ ν σ c (Null.atPoint ha) (Null.atPoint hb)) (ht : t ≠ 0)
    (hd : Depends (shear A B t) (speedSq (shear A B t)) o) : Seed :=
  let hu := shear_ana ha hb t
  let hn := Cylinder.shear_nonzero ha hb ((ConstantMode.guard_at ha hb).mp h.regular).1 t
  ⟨o,![μ,ν,σ,c],t,Null.atPoint ha,Null.atPoint hb,seq hd hu hn,h,ht,actual_chain hd hu hn⟩

lemma fit (ha : AnalyticAt ℝ A o) (hb : AnalyticAt ℝ B o)
    (h : Pair μ ν σ c (Null.atPoint ha) (Null.atPoint hb)) (ht : t ≠ 0)
    (hd : Depends (shear A B t) (speedSq (shear A B t)) o) :
    Parametric.Fits (state data) (display A B μ ν σ c t) (create ha hb h ht hd) := by
  rintro (j|w|j)
  · exact Shows.constant _
  · exact trace_shows (x:=create ha hb h ht hd) (f:=data.R) (A:=shear A B t)
      ⟨shear_ana ha hb t,rfl⟩ w.2
  exact ⟨(stage_dep hd (shear_ana ha hb t)
    (Cylinder.shear_nonzero ha hb ((ConstantMode.guard_at ha hb).mp h.regular).1 t) j.val).ana,rfl⟩

end BiWave

end Heat.Helmholtz.Rational
