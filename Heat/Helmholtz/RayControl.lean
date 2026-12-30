module

public import Heat.Helmholtz.RayAmplitude

@[expose] public section

/-! Adding two readings of a single mode closes the next-order rational recurrence. -/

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

variable {A B : Fin 3 → Batch p} {U V : Fin 3 → germs (p x)}

variable {D : Source p} {w : Slot n → ℝ}

open Heat.Helmholtz.Invertible (Valid)
variable {S : ∀ x, Invertible.Sheet (readVec D.modes x)}

open Conic (RingC pairing direction Isotropic principal_degree adj transported
  restore_smul undo_deg zero_scale)
open Heat.Helmholtz.Invertible (extra sign extra_scale extra_bound Fails chosen)

open Conic (Direction)
variable {o : Point} {H : Fin 3 → germs o} {T : Invertible.Sheet H} {q V : Direction}


variable {R : Readout}

def controls (R : Readout) (D : Source p) (n : ℕ) (b : Bool) : Batch p :=
  (d R.along)^[n] (d (if b then R.side else R.along) (D.modes R.mode))

lemma controls_succ (R : Readout) (D : Source p) (n : ℕ) (b : Bool) :
    controls R D (n+1) b = d R.along (controls R D n b) :=
  Function.iterate_succ_apply' _ _ _

lemma model_read {c : ℂ} (h : Sense s u x v n f (Wave.model (p x) q n c))
    (hv : Probe (readAt p) s u x v) (i : Fin 3)
    (hk : Known (readAt p) s ((d i)^[n] f)) :
    (c * q i ^ n).re = 0 := by
  induction n generalizing f c with
  | zero =>
    have hh := Line.eval_zero (h.base hv hk)
    rw [Wave.model,Line.evaluate_const] at hh
    rwa [pow_zero,mul_one]
  | succ n ih =>
    have hj := h.grad i
    rw [Line.grad,Wave.model_diff] at hj
    rw [pow_succ',←mul_assoc]
    exact ih hj hk

lemma with_controls [Finite I] (hn : 12 ≤ n) (h : Seen s n D)
    (hs : ∀ x, Valid (S x)) (hc : Complete s S)
    (hr : ∀ x, Resolves R (readVec D.modes x))
    (ha : ∀ b, Known (readAt p) s (controls R D n b)) :
    Seen s (n+1) D := by
  refine determine h (fun x w hv => recover_packet hv ?_)
  obtain ⟨q,V,hq,hk,hm,hi,hj⟩ := hr x
  have he : V ≠ 0 := fun hh => hm (congrFun hh _)
  obtain ⟨c,hh⟩ := wave_sense hn h hv (hs x) hc hq he hk
  have hz : c * V R.mode * q R.along ^ n = 0 := by
    apply hj
    · have ht := (hh R.mode).grad R.along
      rw [Line.grad,Wave.model_diff] at ht
      rw [mul_right_comm]
      exact model_read ht hv R.along (ha false)
    have ht := (hh R.mode).grad R.side
    rw [Line.grad,Wave.model_diff] at ht
    rw [mul_right_comm]
    exact model_read ht hv R.along (ha true)
  have h0 := (mul_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (pow_ne_zero n hi))).resolve_right hm
  intro i
  have hf := hh i
  rw [h0,zero_mul,Wave.model_zero] at hf
  have ht := (graded_packet (by omega) h hv 0 i).now.sub hf
  rw [sub_self,sub_zero] at ht
  exact ht.base hv Jet.zero

end Ray

end Heat.Helmholtz.Rational
