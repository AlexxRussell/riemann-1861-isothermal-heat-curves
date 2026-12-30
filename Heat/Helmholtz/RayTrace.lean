module

public import Heat.Helmholtz.RayTop

@[expose] public section

/-! The highest arrays of fixed-eigenvalue Helmholtz solutions have vanishing trace. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Null (diff diff_add diff_mul)
open scoped Line
open Line (smul_diff diff_sum)
open Wave (delta delta_diff delta_zero)

variable {V W : Tensor n}

lemma atWord_add (f g : Batch p) (w : Path n) :
    atWord n (f+g) w = atWord n f w + atWord n g w := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [atWord,d_add,ih];rfl

lemma Top.add (h : Top s u x v f V) (k : Top s u x v g W) :
    Top s u x v (f+g) (V+W) := by
  intro w
  rw [atWord_add]
  exact (h w).add (k w)

lemma jet_word (h : Jet s n f) (w : Path n) : Known (readAt p) s (atWord n f w) := by
  induction n generalizing f with
  | zero => exact h.base
  | succ n ih => exact ih (h.lower (w 0)) (Fin.tail w)

lemma Top.kill (h : Top s u x v f V) (hv : Probe (readAt p) s u x v)
    (hf : Jet s n f) : V = 0 :=
  funext fun w => hv.kill (jet_word hf w) (h w)

lemma trace (f : Batch p) :
    d 0 (d 0 f) + d 1 (d 1 f) + d 2 (d 2 f) = lap f := rfl

lemma harmonic {V : Tensor (n+2)} (h : Top s u x v f V)
    (hv : Probe (readAt p) s u x v) (hl : Jet s n (lap f)) :
    Line.lap (packet (p x) (n+2) V) = 0 := by
  have ht := ((((h.slice 0).slice 0).add ((h.slice 1).slice 1))).add ((h.slice 2).slice 2)
  rw [trace] at ht
  rw [Line.lap,packet_diff h hv,packet_diff h hv,packet_diff h hv,packet_diff (h.slice 0) hv,
    packet_diff (h.slice 1) hv,packet_diff (h.slice 2) hv,←packet_add,←packet_add,ht.kill hv hl,
    packet_zero]

end Ray

end Heat.Helmholtz.Rational
