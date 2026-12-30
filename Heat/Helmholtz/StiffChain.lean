module

public import Heat.Helmholtz.StiffRegion

@[expose] public section

/-! The stored heights are the derivatives of the reconstructed scalar profile. -/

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


lemma Represents.step (h : Represents φ D z T) (j : ℕ) (hj : j < 6) (i : Fin 3) :
    Line.grad (T (height ⟨j,by omega⟩)) i =
      T (height ⟨j+1,by omega⟩) * Line.grad (T root) i :=
  ((h (height ⟨j,by omega⟩)).grad i).eq
    ((h (height ⟨j+1,by omega⟩)).mul ((h root).grad i)) (D.chain i j)

lemma profile_step (hr : AnalyticAt ℝ l o) (hg : AnalyticAt ℝ G (l o))
    (j : ℕ) (i : Fin 3) :
    Line.grad (Null.atPoint ((ScalarJet.analytic_profile hg j).comp hr)) i =
      Null.atPoint ((ScalarJet.analytic_profile hg (j+1)).comp hr) * Line.grad (Null.atPoint hr) i := by
  have ha := ScalarJet.analytic_profile hg j
  apply (Null.eq_iff (anaD (ha.comp hr) (axis i))
    ((ha.deriv.comp hr).mul (anaD hr (axis i)))).mpr
  filter_upwards [hr.eventually_analyticAt,hr.continuousAt.eventually ha.eventually_analyticAt]
    with y hy hg
  simp only [Pi.mul_apply,Function.comp_apply,D_grad (axis i) (hg.comp hy),
    Weighted.grad_scalar hy.differentiableAt hg.differentiableAt,smul_dotProduct,smul_eq_mul,
    D_grad (axis i) hy]

lemma unit_axis (hr : AnalyticAt ℝ l o) (hn : gradient l o ≠ 0) :
    ∃ i, IsUnit (Line.grad (Null.atPoint hr) i) := by
  obtain ⟨i,hi⟩ : ∃ i, gradient l o i ≠ 0 := by
    by_contra! hh
    exact hn (funext hh)
  exact ⟨i,Recovery.unit (by rw [Line.grad_at];exact hi)⟩

lemma profile_heights (h : Represents φ D z T) (hr : AnalyticAt ℝ l o)
    (hn : gradient l o ≠ 0) (hg : AnalyticAt ℝ G (l o)) (hr' : T root = Null.atPoint hr)
    (he : T (height 0) = Null.atPoint (hg.comp hr)) :
    ∀ j : Fin 7, T (height j) = Null.atPoint ((ScalarJet.analytic_profile hg j.val).comp hr) := by
  obtain ⟨i,hi⟩ := unit_axis hr hn
  rintro ⟨j,hj⟩
  induction j with
  | zero => exact he
  | succ j ih =>
    apply hi.mul_right_cancel
    have ht := h.step j (by omega) i
    rw [ih (by omega),hr',profile_step hr hg j i] at ht
    exact ht.symm

end Stiff

end Heat.Helmholtz.Rational
