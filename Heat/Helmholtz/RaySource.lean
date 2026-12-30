module

public import Heat.Helmholtz.RayTower

@[expose] public section

/-! A single collection may contain arbitrary spatial centers, eigenvalues and analytic triples. -/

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

structure Source (p : Ω → Point) where
  modes : Fin 3 → Batch p
  rates : Fin 3 → Ω → ℝ
  eigen : ∀ i, lap (modes i) = const p (rates i) * modes i
  zero : jacobian modes = 0

def Seen (s : I → Batch p) (n : ℕ) (D : Source p) :=
  ∀ i, Jet s n (D.modes i) ∧ Known (readAt p) s (const p (D.rates i))

abbrev Slot (n : ℕ) := Fin 3 × Path (n+1)

def unknown (D : Source p) (n : ℕ) (j : Slot n) := atWord (n+1) (D.modes j.1) j.2

def bump (o : Point) (n : ℕ) (v : Slot n → ℝ) (i : Fin 3) :=
  packet o (n+1) (fun w => v (i,w))

variable {D : Source p} {w : Slot n → ℝ}

lemma top (i : Fin 3) :
    Top s (unknown D n) x w (D.modes i) (fun t : Path (n+1) => w (i,t)) :=
  fun t => Lead.variable (u:=unknown D n) (v:=w) (i,t)

lemma vanishing (h : Seen s n D) (hv : Probe (readAt p) s (unknown D n) x w) :
    ∀ i, bump (p x) n w i ∈ vanish (p x) n :=
  fun i => packet_vanish (top i) hv (h i).1

lemma harmonic_packet (hn : 1 ≤ n) (h : Seen s n D)
    (hv : Probe (readAt p) s (unknown D n) x w) :
    ∀ i, Line.Eigen 0 (bump (p x) n w i) := by
  cases n with
  | zero => omega
  | succ n =>
    intro i
    rw [Line.Eigen,map_zero,zero_mul]
    exact harmonic (top i) hv (by rw [D.eigen];exact (Jet.fixed (h i).2 (d_const _ _) n).mul (h i).1.down)

lemma graded_packet (hn : 1 ≤ n) (h : Seen s n D)
    (hv : Probe (readAt p) s (unknown D n) x w) (m : ℕ) :
    ∀ i, Graded s (unknown D n) x w m (n+1) (D.modes i) (bump (p x) n w i) := by
  cases n with
  | zero => omega
  | succ n =>
    exact fun i => response (top i) hv (h i).1 (D.eigen i) (h i).2 m

lemma recover_packet (hv : Probe (readAt p) s (unknown D n) x w)
    (hz : ∀ i, bump (p x) n w i ∈ vanish (p x) (n+1)) : w = 0 := by
  funext ⟨i,t⟩
  exact congrFun (recover (top i) hv (hz i)) t

end Ray

end Heat.Helmholtz.Rational
