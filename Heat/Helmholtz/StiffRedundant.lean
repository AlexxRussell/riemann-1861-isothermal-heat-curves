module

public import Heat.Helmholtz.StiffCoverage

@[expose] public section

/-! The second mode stored in the rational system is forced by the other entries at every accepted seed. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

open Ray (cart atCart)
variable {D : Bundle p} {z : ComplexBatch p} {b : Bool}

open Realize (Send Transfer)
variable {φ : Transfer s o} {T : Slot → germs o} {y : Slot → ℝ}

open Null (atPoint)
open Fiber.Envelope (shear_ana)
open Metric (ball)
variable {a b' c l : Scalar} {S : Cylinder.Spec} {G : ℝ → ℝ} {U : Set Point} {ε : ℝ}


abbrev atX := spatial (idx 1 0 0 (by decide))
abbrev atY := spatial (idx 0 1 0 (by decide))
abbrev atZ := spatial (idx 0 0 1 (by decide))

def kinetic {R : Type*} [CommRing R] (T : Slot → R) :=
  T atX * T atX + T atY * T atY + T atZ * T atZ

def force {R : Type*} [CommRing R] (T : Slot → R) :=
  T (height 2) * kinetic T - (T (freq 2) * T (height 0) - T (freq 0) * T root * T (height 1))

def forced (y : Slot → ℝ) : ℝ := force y / pressure y

lemma Represents.speed_entry (h : Represents φ D z T) : Send φ D.W (kinetic T) := by
  rw [Bundle.W,gram,dotProduct,Fin.sum_univ_three]
  exact (((h atX).mul (h atX)).add ((h atY).mul (h atY))).add ((h atZ).mul (h atZ))

lemma Represents.energy (h : Represents φ D z T) : Stiff.pressure T * T other = force T := by
  have hr : Send φ (D.X 2 * D.W - (const p D.sigma * D.X 0 - const p D.mu * D.r * D.X 1))
      (force T) :=
    ((h (height 2)).mul h.speed_entry).sub
      (((h (freq 2)).mul (h (height 0))).sub (((h (freq 0)).mul (h root)).mul (h (height 1))))
  apply (h.pressure.mul (h other)).eq hr
  rw [D.energy,add_sub_cancel_left]
  rfl

lemma force_point (hm : ∀ i, evaluate o (T i) = y i) : evaluate o (force T) = force y := by
  simp only [force,kinetic,map_sub,map_mul,map_add,hm]

lemma Represents.entry (h : Represents φ D z T) (hm : ∀ i, evaluate o (T i) = y i)
    (hg : evaluate o (guard o T) ≠ 0) : y other = forced y := by
  have he := congrArg (evaluate o) h.energy
  rw [map_mul,hm,pressure_point hm,force_point hm,mul_comm] at he
  exact (eq_div_iff (show Stiff.pressure y ≠ 0 from (guard_read hm hg).2.2)).mpr he

def Rebuilt : Ray.Result Slot := fun o y T => Local o y T ∧ y other = forced y

theorem full (b : Branch) : Ray.Checked (atlas b) guard Rebuilt := by
  apply Ray.checked (closed (allowed b)) (guard_carries (gather b) (marks b)) (guard_good (gate b))
  intro I s o y φ t h hm ht
  have hs : Represents φ (gather b) (marks b) t := h
  exact ⟨hs.realize hm ht,hs.entry hm ht⟩

end Stiff

end Heat.Helmholtz.Rational
