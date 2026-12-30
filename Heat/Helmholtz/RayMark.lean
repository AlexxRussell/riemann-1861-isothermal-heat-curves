module

public import Heat.Helmholtz.RayRootRow

@[expose] public section

/-! Naming the finite marked root values recovers the additional null-conic tests for every affine probe. -/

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


open ScalarJet (GA)
open Conic (RingC pairing direction)
open Heat.Helmholtz.Invertible (extra sign)

def Marked (s : I → Batch p) (S : ∀ y, Invertible.Sheet (readVec D.modes y))
    (x : Ω) (z : ℂ) :=
  ∃ (Y : ComplexBatch p) (i : Fin 3), ScalarJet.read (p x) (Y x) = z ∧
    (∀ y, (Invertible.order (slope S y) (incline S y) 1).eval (Y y) = 0) ∧
    Simple (select i (curve (slope S) (incline S))) Y ∧
    Known (readAt p) s (re Y) ∧ Known (readAt p) s (im Y)

lemma axis_sense (hn : 12 ≤ n) (h : Seen s n D)
    (hv : Probe (readAt p) s (unknown D n) x w) (i : Fin 3) :
    Sense s (unknown D n) x w n (tangent D i)
      (changeAxis (readVec D.modes x) (bump (p x) n w) i) := by
  cases n with
  | zero => omega
  | succ n =>
    have he := vector_sense (by omega) h hv
    exact sense_cross (he 0) (he 1) i

lemma marked_test {w : Slot (m+4) → ℝ} {z : ℂ} {P : RingC}
    (hn : 12 ≤ m+4) (h : Seen s (m+4) D)
    (hv : Probe (readAt p) s (unknown D (m+4)) x w) (hs : Valid (S x))
    (hz : Marked s S x z) (b : Bool) (hp : P.natDegree + 8 ≤ 2*(m+4+1)) :
    pairing (m+4+1) (bump (p x) (m+4) w)
      (P • extra (readVec D.modes x) (sign b (direction (some z)))) = 0 := by
  obtain ⟨Y,i,rfl,ho,he,hr,hi⟩ := hz
  obtain ⟨hl,hk⟩ := stationary hn h hv hs
  have hy := simple_stationary hl hk i he hr hi
  have h₁ := start_chain (A:=D.modes) (b:=fun y => (S y).u) (c:=fun y => (S y).v)
    hl (fun y => (S y).left) (bump (p x) (m+4) w)
  have h₂ := start_chain (A:=D.modes) (b:=fun y => (S y).v) (c:=fun y => (S y).r)
    hk (fun y => (S y).right) (bump (p x) (m+4) w)
  have ht := selected h₁ h₂ (axis_sense hn h hv) hy ho hv
  have hh := layer (by omega) h hv
  exact probe_extra (n:=m+1) hh
    (probe_coefficient (S:=S x) hh ht) b (by omega)

end Ray

end Heat.Helmholtz.Rational
