module

public import Heat.Helmholtz.InputsMeasurements

@[expose] public section

/-! An integral shear makes any of the directions (1,r,0) the first coordinate axis. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Parametric
open Null (germs)
open Line (evaluate)
open Realize (ringAt Compatible Send Transfer)
open Ray (Univariate)
open Heat.Helmholtz.Rational.Cauchy (First)
variable {Ω : Type} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

open MvPolynomial (pderiv)
open Fibre (pointAt sample)
open Ray (data data_succ keep_known)
variable {b : Fin n → K} {s : I → Batch p} {t : J → Batch p} {f : Batch p}

variable {Ω' Ω'' : Type} {ρ : Ω' → Ω}

open Null (rep atPoint diff)
variable {z : Point} {A : Scalar} {r : ℤ}

def shear (r : ℤ) (x : Point) := x + (r:ℝ) • x 0 • axis 1

lemma shear_cancel (r : ℤ) (x : Point) : shear (-r) (shear r x) = x := by
  have he : shear r x 0 = x 0 := by simp [shear,axis]
  rw [shear,he,shear,Int.cast_neg,neg_smul,add_neg_cancel_right]

lemma shear_restore (r : ℤ) (x : Point) : shear r (shear (-r) x) = x := by
  simpa only [neg_neg] using shear_cancel (-r) x

lemma shear_analytic (r : ℤ) (x : Point) : AnalyticAt ℝ (shear r) x :=
  by
  have h : AnalyticAt ℝ (fun y : Point => y 0 • axis 1) x :=
    (anaCoord (A:=fun x => x) analyticAt_id 0).smul analyticAt_const
  have k : AnalyticAt ℝ (fun _ : Point => (r:ℝ)) x := analyticAt_const
  exact analyticAt_id.add (k.smul h)

lemma shear_tendsto (r : ℤ) (x : Point) :
    Tendsto (shear r) (𝓝 (shear (-r) x)) (𝓝 x) := by
  simpa only [shear_restore] using (shear_analytic r (shear (-r) x)).continuousAt.tendsto

lemma shear_diff (r : ℤ) (x v : Point) : D v (shear r) x = shear r v := by
  have hc := anaCoord (A:=fun x => x) (x:=x) analyticAt_id 0
  have hh : AnalyticAt ℝ (fun y : Point => y 0 • axis 1) x := hc.smul analyticAt_const
  have hk : AnalyticAt ℝ (fun _ : Point => (r:ℝ)) x := analyticAt_const
  have hu : AnalyticAt ℝ (fun y : Point => (r:ℝ) • y 0 • axis 1) x := hk.smul hh
  have hi : AnalyticAt ℝ (fun y : Point => y) x := analyticAt_id
  unfold shear
  rw [D_add _ hi hu,D_smul _ hk hh,D_smul _ hc analyticAt_const,D_const,D_const,
    D_coord (A:=fun x => x) _ analyticAt_id,D_id]
  simp

end Parametric

end Heat.Helmholtz.Rational
