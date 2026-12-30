module

public import Heat.Helmholtz.ConstantSource

@[expose] public section

/-! A nontrivial shear of two eigenmodes is bi-Helmholtz. The right mode follows from one Laplacian. -/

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

def mix (a b : germs o) (t : ℝ) := a + Null.const o t * b

lemma lap_scale (a : germs o) (t : ℝ) :
    Line.lap (Null.const o t * a) = Null.const o t * Line.lap a := by
  simp only [Line.lap,Null.diff_mul,Null.diff_const,zero_mul,zero_add,mul_add]

lemma drift (h : Pair μ ν σ c a b) (t : ℝ) :
    Line.lap (mix a b t) = Null.const o μ * mix a b t +
      Null.const o (t*(ν-μ)) * b := by
  rw [mix,Line.lap_add,lap_scale,h.first,h.second,map_mul,map_sub]
  ring

lemma wave_mix (h : Pair μ ν σ c a b) (t : ℝ) :
    Line.lap (Line.lap (mix a b t)) =
      (Null.const o μ+Null.const o ν)*Line.lap (mix a b t) -
        Null.const o μ*Null.const o ν*mix a b t := by
  rw [drift h,Line.lap_add,lap_scale,lap_scale,h.second,drift h]
  ring

lemma read_mix (h : Pair μ ν σ c a b) (ht : t ≠ 0) :
    Null.const o (t*(ν-μ))⁻¹ * (Line.lap (mix a b t) - Null.const o μ * mix a b t) = b := by
  have he : t * (ν-μ) ≠ 0 := mul_ne_zero ht (sub_ne_zero.mpr h.distinct.1.symm)
  rw [drift h,add_sub_cancel_left,←mul_assoc,←map_mul,inv_mul_cancel₀ he,map_one,one_mul]

structure Chain (r : germs o) (W : Fin 4 → germs o) : Prop where
  speed : Umbilic.speed r = W 0
  step : ∀ j : Fin 3, ∀ i, Line.grad (W j.castSucc) i = W j.succ * Line.grad r i

end BiWave

end Heat.Helmholtz.Rational
