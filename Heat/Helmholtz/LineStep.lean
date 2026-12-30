module

public import Heat.Helmholtz.LineSignature

@[expose] public section

/-! One Cauchy datum completes each successive Helmholtz jet on a line. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


open Complex Fiber

variable {u v t p : Point} {f : germs p} {q μ : ℝ} {n : ℕ}

/-- The leading homogeneous term is harmonic. -/
def TraceFree (n : ℕ) (f : germs p) := ∀ k < n, lap f ∈ vanish p k

lemma Eigen.trace (h : Eigen μ f) (hf : f ∈ vanish p n) : TraceFree n f := by
  intro k hk
  rw [show lap f = _ from h]
  exact (vanish p k).mul_mem_left _ (restrict hf hk.le)

lemma TraceFree.diff (h : TraceFree (n+1) f) (u : Point) : TraceFree n (Null.diff u f) := by
  intro k hk
  rw [lap_diff]
  exact lower (h (k+1) (by omega)) u

lemma step_zero (h : Scaled u v t q) (he : TraceFree 1 f)
    (ht : diff t f ∈ vanish p 1) (w : Point) :
    (q:ℂ) * sig u v 0 (diff w f) = leg u v w * sig u v 1 f := by
  have hx := resolve h w (diff u f)
  have hy := resolve h w (diff v f)
  have hz := wave_trace h f
  rw [comm w u,comm t u,eval_zero (lower ht u),mul_zero,add_zero] at hx
  rw [comm w v,comm u v,comm t v,eval_zero (lower ht v),mul_zero,add_zero] at hy
  rw [eval_zero (he 0 (by omega)),eval_zero (lower ht t),mul_zero,add_zero] at hz
  apply Complex.ext
  · simp [sig,leg]
    linarith
  simp [sig,leg]
  linear_combination -hy + (w ⬝ᵥ v) * hz

lemma step (h : Scaled u v t q) (he : TraceFree (n+1) f)
    (ht : diff t f ∈ vanish p (n+1)) (w : Point) :
    (q:ℂ) * sig u v n (diff w f) = leg u v w * sig u v (n+1) f := by
  induction n generalizing f with
  | zero => exact step_zero h he ht w
  | succ n ih =>
    rw [sig,comm u w]
    exact ih (he.diff u) (by rw [comm t u]; exact lower ht u)

lemma complete_zero (h : Scaled u v t q) (hf : f ∈ vanish p 0)
    (ht : diff t f ∈ vanish p 0) (hz : sig u v 0 f = 0) : f ∈ vanish p 1 := by
  have hx := congrArg Complex.re hz
  have hy := congrArg Complex.im hz
  simp [sig] at hx hy
  apply next (eval_zero hf)
  intro w
  apply zero_jet.mpr
  apply mul_left_cancel₀ h.ne
  rw [resolve h w,hx,hy,eval_zero ht]
  ring

theorem complete (h : Scaled u v t q) (he : TraceFree n f) (hf : f ∈ vanish p n)
    (ht : diff t f ∈ vanish p n) (hz : sig u v n f = 0) : f ∈ vanish p (n+1) := by
  induction n generalizing f with
  | zero => exact complete_zero h hf ht hz
  | succ n ih =>
    apply next (eval_zero hf)
    intro w
    apply ih (he.diff w) (lower hf w) (by rw [comm t w]; exact lower ht w)
    apply mul_left_cancel₀ (ofReal_ne_zero.mpr h.ne)
    rw [step h he ht,hz,mul_zero,mul_zero]

end Heat.Helmholtz.Line
