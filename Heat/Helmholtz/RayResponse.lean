module

public import Heat.Helmholtz.RayTrace

@[expose] public section

/-! Bridge the polynomial leading jet and the graded probe calculus, including faithful recovery of every array entry. -/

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
open Line (smul_diff diff_sum)
open Wave (delta delta_diff delta_zero)

lemma sense_top {V : Tensor (n+1)} (h : Top s u x v f V)
    (hv : Probe (readAt p) s u x v) (hf : Jet s n f) :
    Sense s u x v (n+1) f (packet (p x) (n+1) V) := by
  induction n generalizing f with
  | zero =>
    refine ⟨hf.base,packet_value _ _,fun i => ?_⟩
    rw [Line.grad,packet_diff h hv,Sense,packet,Line.evaluate_const]
    exact h.slice i ![]
  | succ n ih =>
    refine ⟨hf.base,packet_value _ _,fun i => ?_⟩
    rw [Line.grad,packet_diff h hv]
    exact ih (h.slice i) (hf.lower i)

lemma recover {V : Tensor n} (h : Top s u x v f V) (hv : Probe (readAt p) s u x v)
    (hz : packet (p x) n V ∈ vanish (p x) n) : V = 0 := by
  induction n generalizing f with
  | zero =>
    rw [Line.zero_jet,packet,Line.evaluate_const] at hz
    funext w
    rw [Subsingleton.elim w (![] : Path 0)]
    exact hz
  | succ n ih =>
    have hs (i : Fin 3) : slice V i = 0 :=
      ih (h.slice i) (by rw [←packet_diff h hv];exact Line.lower hz _)
    funext w
    have he := congrFun (hs (w 0)) (Fin.tail w)
    rw [slice,Fin.cons_self_tail] at he
    exact he

lemma packet_vanish {V : Tensor (n+1)} (h : Top s u x v f V)
    (hv : Probe (readAt p) s u x v) (hf : Jet s n f) :
    packet (p x) (n+1) V ∈ vanish (p x) n :=
  (sense_top h hv hf).down.base hv hf

lemma response {V : Tensor (n+2)} {μ : Ω → ℝ} (h : Top s u x v f V)
    (hv : Probe (readAt p) s u x v) (hf : Jet s (n+1) f)
    (hl : lap f = const p μ*f) (hμ : Known (readAt p) s (const p μ)) (m : ℕ) :
    Graded s u x v m (n+2) f (packet (p x) (n+2) V) :=
  grade hf hl hμ (sense_top h hv hf)
    (harmonic h hv (by rw [hl];exact (Jet.fixed hμ (d_const _ _) n).mul hf.down)) m

end Ray

end Heat.Helmholtz.Rational
