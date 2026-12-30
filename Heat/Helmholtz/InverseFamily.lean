module

public import Heat.Helmholtz.InverseChain

@[expose] public section

/-! Polynomial families with analytic spatial coefficients, together with their exact representatives over spatial germs. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


open ScalarJet (Uses test derivativeFamily)

inductive Tracks (p : Point) : (Point → RingC) → Bin p → Prop
  | scalar {f : Scalar} (h : AnalyticAt ℝ f p) :
      Tracks p (fun y => C (f y : ℂ)) (C (lift p (Null.atPoint h)))
  | fixed (P : RingC) : Tracks p (fun _ => P) (P.map (solid p))
  | plus {F G : Point → RingC} {A B : Bin p} (h : Tracks p F A) (k : Tracks p G B) :
      Tracks p (fun y => F y + G y) (A+B)
  | minus {F G : Point → RingC} {A B : Bin p} (h : Tracks p F A) (k : Tracks p G B) :
      Tracks p (fun y => F y - G y) (A-B)
  | times {F G : Point → RingC} {A B : Bin p} (h : Tracks p F A) (k : Tracks p G B) :
      Tracks p (fun y => F y * G y) (A*B)

variable {p : Point} {F G : Point → RingC} {A B : Bin p} {ι : Type*}

lemma tracks_zero (p : Point) : Tracks p (fun _ => 0) 0 := by
  simpa only [Polynomial.map_zero] using Tracks.fixed (p := p) 0

lemma tracks_sum [Fintype ι] {F : ι → Point → RingC} {A : ι → Bin p}
    (h : ∀ i, Tracks p (F i) (A i)) : Tracks p (fun y => ∑ i, F i y) (∑ i, A i) := by
  classical
  suffices ∀ S : Finset ι, Tracks p (fun y => ∑ i ∈ S, F i y) (∑ i ∈ S, A i) from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tracks_zero p
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).plus ih

lemma Tracks.read_eq (h : Tracks p F A) : A.map (read p) = F p := by
  induction h with
  | scalar h => rw [Polynomial.map_C,ScalarJet.read_lift]; rfl
  | fixed P => rw [Polynomial.map_map,read_solid,Polynomial.map_id]
  | plus _ _ ih ij => rw [Polynomial.map_add,ih,ij]
  | minus _ _ ih ij => rw [Polynomial.map_sub,ih,ij]
  | times _ _ ih ij => rw [Polynomial.map_mul,ih,ij]

lemma Tracks.deriv (h : Tracks p F A) : Tracks p (derivativeFamily F) A.derivative := by
  change Tracks p (fun y => (F y).derivative) A.derivative
  induction h with
  | scalar h => simp only [derivative_C]; exact tracks_zero p
  | fixed P => rw [derivative_map]; exact Tracks.fixed _
  | plus _ _ ih ij => simp only [map_add]; exact ih.plus ij
  | minus _ _ ih ij => simp only [map_sub]; exact ih.minus ij
  | times h k ih ij =>
    simp only [derivative_mul]
    exact (ih.times k).plus (h.times ij)

lemma Tracks.analytic (h : Tracks p F A) (z : ℂ) : AnalyticAt ℝ (test F) (p,z) := by
  change AnalyticAt ℝ (fun t : Point × ℂ => (F t.1).eval t.2) (p,z)
  induction h with
  | scalar h =>
    simp only [eval_C]
    exact (Complex.ofRealCLM.analyticAt _).comp
      (h.comp (ContinuousLinearMap.fst ℝ Point ℂ |>.analyticAt _))
  | fixed P =>
    exact (ContinuousLinearMap.snd ℝ Point ℂ |>.analyticAt _).aeval_polynomial P
  | plus _ _ ih ij => simp only [eval_add]; exact ih.add ij
  | minus _ _ ih ij => simp only [eval_sub]; exact ih.sub ij
  | times _ _ ih ij => simp only [eval_mul]; exact ih.mul ij

lemma uses_sub {z w : GA p} {f g : Point → ℂ} (h : Uses z f) (k : Uses w g) :
    Uses (z-w) (fun y => f y - g y) := by
  rw [Uses,QuadraticAlgebra.re_sub,QuadraticAlgebra.im_sub]
  change z.re.val - w.re.val = _ ∧ z.im.val - w.im.val = _
  rw [h.1,h.2,k.1,k.2]
  exact ⟨rfl,rfl⟩

lemma Tracks.represents (h : Tracks p F A) {z : GA p} {g : Point → ℂ} (hz : Uses z g) :
    Uses (A.eval z) (fun y => (F y).eval (g y)) := by
  induction h with
  | scalar h => simp only [eval_C]; exact Uses.lift h
  | fixed P => exact hz.poly P
  | plus _ _ ih ij => simp only [eval_add]; exact ih.add ij
  | minus _ _ ih ij => simp only [eval_sub]; exact uses_sub ih ij
  | times _ _ ih ij => simp only [eval_mul]; exact ih.mul ij

lemma Tracks.zero (h : Tracks p F A) {z : GA p} {g : Point → ℂ} (hz : Uses z g)
    (he : ∀ᶠ y in 𝓝 p, (F y).eval (g y) = 0) : A.eval z = 0 :=
  (h.represents hz).eq_zero he

end Heat.Helmholtz.Invertible
