module

public import Heat.Helmholtz.StiffChain

@[expose] public section

/-! Recover the sheared coordinates and all Cartesian derivative entries from the realized modes. -/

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


lemma Represents.cartesian (h : Represents φ D z T) (i : Coordinate) :
    T (spatial i) = atCart (T root) i.1.val i.2.1.val i.2.2.val := by
  apply (h (spatial i)).eq
    (Ray.descend (Ray.descend (Ray.descend (h root) 2 _) 1 _) 0 _)
  rfl

lemma Represents.stored (h : Represents φ D z T) (hm : ∀ i, evaluate o (T i) = y i) (b : Bool) :
    T (shear b) = Null.const o (y (shear b)) := by
  have he : Send φ (const p (if b then D.offset else D.kappa)) (T (shear b)) := h (shear b)
  rw [←hm]
  exact he.const

lemma shear_point (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b' o) (k : ℝ) :
    Null.atPoint (shear_ana ha hb k) =
      Null.atPoint ha + Null.const o k * Null.atPoint hb := rfl

lemma Represents.extract (h : Represents φ D z T) (hm : ∀ i, evaluate o (T i) = y i)
    (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b' o) (hc : AnalyticAt ℝ c o)
    (he : Stiff.modes T = ![Null.atPoint ha,Null.atPoint hb,Null.atPoint hc]) :
    T root = Null.atPoint (shear_ana ha hb (spec y).k) ∧
    T other = Null.atPoint hb ∧
    T (height 0) = Null.atPoint (shear_ana hc hb (-(spec y).d)) := by
  have h₀ : T root - T (shear false) * T other = Null.atPoint ha := congrFun he 0
  have h₁ : T other = Null.atPoint hb := congrFun he 1
  have h₂ : T (height 0) + T (shear true) * T other = Null.atPoint hc := congrFun he 2
  rw [h.stored hm,h₁] at h₀ h₂
  refine ⟨?_,h₁,?_⟩
  · rw [shear_point ha hb]
    exact sub_eq_iff_eq_add.mp h₀
  rw [shear_point hc hb,map_neg,neg_mul,←sub_eq_add_neg]
  exact eq_sub_of_add_eq h₂

lemma modes_of {V : Fin 3 → germs o}
    (h : Ray.entries 0 (Ray.frequency (sectionOf y)) V = sectionOf T) : modes T = V :=
  funext fun i => (congrFun h (.inr (i,0,0))).symm

end Stiff

end Heat.Helmholtz.Rational
