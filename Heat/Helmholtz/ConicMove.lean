module

public import Heat.Helmholtz.ConicMoment

@[expose] public section

/-! The identities for multiplication by s and s² on trace-free spatial moments. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Complex

variable {p : Point} {d i : ℕ} {f : germs p}

lemma move₂ (f : germs p) (hi : i ≤ 2*d) :
    moment (d+1) f (i+2) = -moment d (dx f) i - I * moment d (dy f) i := by
  induction d generalizing i f with
  | zero =>
    rw [show i = 2*0 by omega]
    exact back _ _
  | succ d ih =>
    by_cases h : i ≤ 2*d
    · rw [front f (by omega),ih _ h,ih _ h,front (dx f) h,front (dy f) h]
      simp only [dx,dy,comm (axis 0) (axis 1)]
      ring
    rcases (show i = 2*d+1 ∨ i = 2*(d+1) by omega) with rfl|rfl
    · rw [show 2*d+1+2 = 2*(d+1)+1 by omega,penultimate,penultimate,penultimate,
        show 2*(d+1) = 2*d+2 by omega,back]
      simp only [dx,dy,dz,comm (axis 2) (axis _)]
    exact back _ _

lemma cross_trace (hf : TraceFree (d+1) f) (i : ℕ) :
    moment d (dx (dx f)) i + moment d (dy (dy f)) i + moment d (dz (dz f)) i = 0 := by
  simpa only [Line.lap,moment_add] using moment_zero (hf d (by omega)) i

lemma move₁ (hf : TraceFree d f) (hi : i ≤ 2*d) :
    moment (d+1) f (i+1) = moment d (dz f) i := by
  induction d generalizing i f with
  | zero =>
    rw [show i = 2*0 by omega]
    exact penultimate _ _
  | succ d ih =>
    by_cases h : i ≤ 2*d
    · rw [front f (by omega),ih (hf.diff _) h,ih (hf.diff _) h,front (dz f) h]
      simp only [dx,dy,dz,comm (axis 2) (axis _)]
    rcases (show i = 2*d+1 ∨ i = 2*(d+1) by omega) with rfl|rfl
    · rw [show 2*d+1+1 = 2*d+2 by omega,front f (by omega),back,back,penultimate]
      simp only [dx,dy,comm (axis 0) (axis 1)]
      linear_combination -cross_trace hf (2*d) + moment d (dy (dy f)) (2*d) * I_sq
    exact penultimate _ _

end Heat.Helmholtz.Conic
