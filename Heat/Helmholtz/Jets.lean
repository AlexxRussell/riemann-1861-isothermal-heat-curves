module

public import Heat.Helmholtz.Lift
public import Heat.Flows.Chart
public import Heat.Flows.Relabel
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section

/-! The three successive directional derivatives of the Gram data.  We keep the
unnormalized field throughout, so these formulas extend analytically across
the critical locus of the chosen pair. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a b c : Scalar} {x : Point} {A B : Point → Point}

def tangent (a b : Scalar) (x : Point) := gradient a x ⨯₃ gradient b x

def Z (a b : Scalar) (f : Point → E) (x : Point) := fderiv ℝ f x (tangent a b x)

def first (a b : Scalar) := Z a b (gram a b)

def second (a b : Scalar) := Z a b (first a b)

def third (a b : Scalar) := Z a b (second a b)

def wedge (a b : Scalar) (x : Point) := first a b x ⨯₃ second a b x

def volume (a b : Scalar) (x : Point) := wedge a b x ⬝ᵥ third a b x

lemma anaCoord (h : AnalyticAt ℝ A x) (i : Fin 3) :
    AnalyticAt ℝ (fun p => A p i) x :=
  (contDiffAt_pi.mp (h.contDiffAt (n := ω)) i).analyticAt

lemma anaCross (ha : AnalyticAt ℝ A x) (hb : AnalyticAt ℝ B x) :
    AnalyticAt ℝ (fun p => A p ⨯₃ B p) x := by
  apply ContDiffAt.analyticAt
  rw [contDiffAt_pi]
  intro i
  have aux (j k : Fin 3) :=
    (((anaCoord ha j).mul (anaCoord hb k)).sub ((anaCoord ha k).mul
      (anaCoord hb j))).contDiffAt (n := ω)
  fin_cases i
  · exact aux 1 2
  · exact aux 2 0
  · exact aux 0 1

lemma anaDot (ha : AnalyticAt ℝ A x) (hb : AnalyticAt ℝ B x) :
    AnalyticAt ℝ (fun p => A p ⬝ᵥ B p) x := by
  simp only [dot₃]
  have aux (j : Fin 3) := (anaCoord ha j).mul (anaCoord hb j)
  exact ((aux 0).add (aux 1)).add (aux 2)

lemma anaGrad (ha : AnalyticAt ℝ a x) : AnalyticAt ℝ (gradient a) x := by
  apply ContDiffAt.analyticAt
  rw [contDiffAt_pi]
  intro i
  have hd : ContDiffAt ℝ ω (fun p => fderiv ℝ a p (Pi.single i 1)) x :=
    ha.fderiv.contDiffAt.clm_apply contDiffAt_const
  apply hd.congr_of_eventuallyEq
  filter_upwards [ha.eventually_analyticAt] with p hp
  exact (partial_at hp.differentiableAt i).deriv

lemma anaTangent (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (tangent a b) x := anaCross (anaGrad ha) (anaGrad hb)

lemma anaGram (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (gram a b) x := by
  apply ContDiffAt.analyticAt
  rw [contDiffAt_pi]
  intro i
  fin_cases i
  · exact (anaDot (anaGrad ha) (anaGrad ha)).contDiffAt
  · exact (anaDot (anaGrad ha) (anaGrad hb)).contDiffAt
  · exact (anaDot (anaGrad hb) (anaGrad hb)).contDiffAt

lemma anaZ [CompleteSpace E] {f : Point → E}
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (Z a b f) x :=
  (hf.fderiv.contDiffAt.clm_apply (anaTangent ha hb).contDiffAt).analyticAt

lemma anaFirst (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (first a b) x := anaZ ha hb (anaGram ha hb)

lemma anaSecond (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (second a b) x := anaZ ha hb (anaFirst ha hb)

lemma anaThird (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (third a b) x := anaZ ha hb (anaSecond ha hb)

lemma anaWedge (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (wedge a b) x := anaCross (anaFirst ha hb) (anaSecond ha hb)

lemma anaVolume (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    AnalyticAt ℝ (volume a b) x := anaDot (anaWedge ha hb) (anaThird ha hb)

lemma Z_scalar (a b : Scalar) (hc : DifferentiableAt ℝ c x) :
    Z a b c x = gradient c x ⬝ᵥ tangent a b x := derivative_dot hc _

lemma first_regular (h : first a b x ≠ 0) : regular a b x := by
  intro hs
  apply h
  simp [first, Z, tangent, hs]

lemma wedge_first (h : wedge a b x ≠ 0) : first a b x ≠ 0 := by
  intro hs
  apply h
  simp [wedge, hs]

lemma volume_wedge (h : volume a b x ≠ 0) : wedge a b x ≠ 0 := by
  intro hs
  apply h
  simp [volume, hs]

end Heat.Helmholtz
