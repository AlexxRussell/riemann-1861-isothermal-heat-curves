module

public import Heat.Helmholtz.StiffRead

@[expose] public section

/-! The regularity test includes the Gram wedge, profile curvature and pressure. -/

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


def pressure {R : Type*} [CommRing R] (T : Slot → R) :=
  T (shear true) * (T (freq 2) - T (freq 1)) -
    T (shear false) * (T (freq 1) - T (freq 0)) * T (height 1)

def guard : Ray.Test Slot := fun o T =>
  Ray.gate 0 o (sectionOf T) * T (height 2) * pressure T

def guardAt (D : Bundle p) := Ray.gateAt D.source * D.X 2 * D.Q

lemma guard_good (h : Good (readAt p) (Ray.gateAt D.source)) :
    Good (readAt p) (guardAt D) := (h.mul (fun x => (D.field x).curved)).mul D.pressure

lemma Represents.pressure (h : Represents φ D z T) : Send φ D.Q (pressure T) := by
  rw [Bundle.Q,D.const_delta,D.const_eta]
  exact ((h (shear true)).mul ((h (freq 2)).sub (h (freq 1)))).sub
    (((h (shear false)).mul ((h (freq 1)).sub (h (freq 0)))).mul (h (height 1)))

lemma guard_carries (D : Bundle p) (z : ComplexBatch p) :
    Ray.Carries (state D z) (guardAt D) guard := by
  intro I s o φ T h
  have hr : Represents φ D z T := h
  exact ((Ray.gate_carries D.source 0 hr.modes).mul (hr (height 2))).mul hr.pressure

lemma pressure_point (hm : ∀ i, evaluate o (T i) = y i) : evaluate o (pressure T) = pressure y := by
  simp only [pressure,map_mul,map_sub,hm]

lemma guard_read (hm : ∀ i, evaluate o (T i) = y i) (hg : evaluate o (guard o T) ≠ 0) :
    evaluate o (Ray.gate 0 o (sectionOf T)) ≠ 0 ∧ y (height 2) ≠ 0 ∧
      (spec y).δ - (spec y).η * y (height 1) ≠ 0 := by
  rw [guard,map_mul,map_mul,hm,pressure_point hm] at hg
  exact ⟨left_ne_zero_of_mul (left_ne_zero_of_mul hg),right_ne_zero_of_mul
    (left_ne_zero_of_mul hg),right_ne_zero_of_mul hg⟩

end Stiff

end Heat.Helmholtz.Rational
