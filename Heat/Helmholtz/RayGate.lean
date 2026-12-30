module

public import Heat.Helmholtz.RaySource

@[expose] public section

/-! The seven null-conic tests imply universal rational recovery whenever their homogeneous kernel is trivial. -/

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

lemma layer (hn : 1 ≤ n) (h : Seen s n D)
    (hv : Probe (readAt p) s (unknown D n) x w) : Line.Layer n (bump (p x) n w) :=
  ⟨fun i => (harmonic_packet hn h hv i).trace (vanishing h hv i),vanishing h hv⟩

lemma conditions (hn : 7 ≤ n) (h : Seen s n D) (hv : Probe (readAt p) s (unknown D n) x w) :
    Conic.Tests (n+1) (Conic.roots (readVec D.modes x)) (Conic.pairing (n+1) (bump (p x) n w)) := by
  intro k hk P hp
  exact Conic.pair_row (by omega) (layer (by omega) h hv)
    (high_rows hv (graded_packet (by omega) h hv 6) hn D.zero
      (harmonic_packet (by omega) h hv) (vanishing h hv) k hk) hp

lemma extend_jet (h : Jet s n f)
    (ht : ∀ w, Known (readAt p) s (atWord (n+1) f w)) : Jet s (n+1) f := by
  induction n generalizing f with
  | zero => exact ⟨h.base,fun i => ht (Fin.cons i ![])⟩
  | succ n ih =>
    exact ⟨h.base,fun i => ih (h.lower i) (fun w => by rw [←atWord_cons];exact ht _)⟩

theorem determine [Finite I] (h : Seen s n D)
    (hj : ∀ x w, Probe (readAt p) s (unknown D n) x w → w = 0) : Seen s (n+1) D := by
  have ht := reconstruct hj
  exact fun i => ⟨extend_jet (h i).1 (fun w => ht (i,w)),(h i).2⟩

theorem decisive [Finite I] (hn : 12 ≤ n) (h : Seen s n D)
    (hd : ∀ x, Conic.Decisive (readVec D.modes x)) : Seen s (n+1) D := by
  refine determine h (fun x w hv => recover_packet hv ?_)
  exact Conic.raise (layer (by omega) h hv)
    (hd x (by omega) (conditions (by omega) h hv))

end Ray

end Heat.Helmholtz.Rational
