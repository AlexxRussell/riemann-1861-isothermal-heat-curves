module

public import Heat.Helmholtz.RealizeEigen
public import Heat.Helmholtz.CylinderBochner

@[expose] public section

/-! Vertical flatness descends to labels because the rate at a regular mark detects submersivity. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

open Null (germs)
open Line (evaluate)
variable {Ω I J : Type*} {p : Ω → Point} {o : Point} {s : I → Batch p}
  {f g : Batch p} {i : Fin 3}

variable {L : System87} {u : Index → Batch p}

open Recovery (ChartType Slots Indices)
variable {k : ChartType} {l : Fin 4} {y : Index → ℝ}

variable {H : Family p} {φ : Transfer s o} {t : Index → germs o}
  {a b c : germs o}

open Fiber (Submersion NormalizedLine Ordinary parameter)
variable {A B C : Scalar} {F : Labels → ℝ} {M : Recovery.Law}

lemma rate_submersion (h : Spatial t) (hm : Mark t y) (hr : Regular y)
    (hA : AnalyticAt ℝ A o) (hB : AnalyticAt ℝ B o)
    (ha : Null.atPoint hA = base t false) (hb : Null.atPoint hB = base t true) :
    Submersion A B o ∧ Z A B (parameter A B) o ≠ 0 := by
  have hh := hr.1
  rw [←h.height_eq hm,←ha,←hb] at hh
  simp only [vertical,Umbilic.speed,Line.grad_at,Line.cross_pack,Line.dot_pack,
    Umbilic.walk_pack,Line.evaluate_at] at hh
  have hv : Z A B (parameter A B) o ≠ 0 := hh
  refine ⟨⟨hA,hB,?_⟩,hv⟩
  intro hn
  apply hv
  rw [Z,show tangent A B o = 0 from hn,map_zero]

lemma descend (h : Submersion A B o) (hv : vertical (Null.atPoint h.aa) (Null.atPoint h.ab) c = 0) :
    ∃ F : Labels → ℝ, ∃ hF : AnalyticAt ℝ F (pair A B o), Null.atPoint (hF.comp h.pair_ana) = c := by
  obtain ⟨C,hC,rfl⟩ := Null.rep c
  simp only [vertical,Line.grad_at,Line.cross_pack,Umbilic.walk_pack,Null.zero_iff] at hv
  obtain ⟨F,hF,he⟩ := h.factor (show Fiber.Basic (tangent A B) o C from ⟨hC,hv⟩)
  exact ⟨F,hF,(Null.eq_iff _ _).mpr he.symm⟩

def liftVec (X Y : Labels → ℝ) (r : ℝ) (z : Labels) : Point := ![X z,Y z,r]

lemma lift_analytic {G : Labels → ℝ} {z : Labels} (hf : AnalyticAt ℝ F z)
    (hg : AnalyticAt ℝ G z) (r : ℝ) : AnalyticAt ℝ (liftVec F G r) z := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i
  · exact hf.contDiffAt
  · exact hg.contDiffAt
  exact contDiffAt_const

end Realize

end Heat.Helmholtz.Rational
