module

public import Heat.Normal.Exceptional
public import Mathlib.FieldTheory.RatFunc.Luroth

@[expose] public section

/-!
# A faithful affine line

A homogeneous polynomial killed by a fixed polynomial vector field is determined
by its restriction to any line transverse to the field and radial direction.
This avoids assuming a generic line does not acquire extra relations.
-/

noncomputable section
namespace Heat.Normal
open MvPolynomial Matrix
open scoped Topology

def line (a : Point) (k : Ix) (s : ℝ) : Point := Function.update a k s

def detAt (T : Field3) (k : Ix) : Poly := (X ⨯₃ T) k

lemma det_value (T : Field3) (k : Ix) (a : Point) :
    eval a (detAt T k) = (a ⨯₃ atPoint T a) k := by
  fin_cases k <;> simp [detAt, atPoint, cross_apply]

lemma slice_derivative (a : Point) (k : Ix) (p : Poly) (s : ℝ) :
    HasDerivAt (fun t => eval (line a k t) p) (eval (line a k s) (pderiv k p)) s := by
  simpa only [line, realize, Function.update_self, Function.update_idem]
    using coordinate_derivative k p (line a k s)

theorem transverse_ext (a : Point) (k : Ix) (T : Field3)
    (ha : (a ⨯₃ atPoint T a) k ≠ 0)
    (f : Poly) {n : ℕ} (hf : f.IsHomogeneous n) (ht : transport T f = 0)
    (h : ∀ s : ℝ, eval (line a k s) f = 0) : f = 0 := by
  have he : transport X f = n • f := by
    simpa only [transport, Fin.sum_univ_three] using hf.sum_X_mul_pderiv
  have ht' : transport T f = (0 : ℕ) • f := by rw [ht, zero_smul]
  let d (s : ℝ) := eval (line a k s) (detAt T k)
  have van : ∀ m : ℕ, ∀ l : Word, l.length ≤ m → ∀ s, d s ≠ 0 →
      eval (line a k s) (jet l f) = 0 := by
    intro m
    induction m with
    | zero =>
      intro l hl s _
      have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst l
      exact h s
    | succ m ih =>
      intro l hl s hs
      cases l with
      | nil => exact h s
      | cons i l =>
        have hl' : l.length ≤ m := by simpa using hl
        let b := line a k s
        have lo : ∀ w : Word, w.length ≤ l.length → eval b (jet w f) = 0 :=
          fun w hw => ih w (hw.trans hl') s hs
        have h₁ : b ⬝ᵥ grad (jet l f) b = 0 := by
          have hX : atPoint X b = b := by ext r; exact eval_X _
          simpa only [hX] using first_transport b l f X he lo
        have h₂ := first_transport b l f T ht' lo
        have hd : (b ⨯₃ atPoint T b) k ≠ 0 := by rw [← det_value]; exact hs
        have hn : b ⨯₃ atPoint T b ≠ 0 := fun eq => hd (congrFun eq k)
        have near : ∀ᶠ t in 𝓝 s, d t ≠ 0 :=
          (slice_derivative a k (detAt T k) s).continuousAt.eventually_ne hs
        have hh : HasDerivAt (fun _ : ℝ => (0:ℝ)) (eval b (pderiv k (jet l f))) s :=
          (slice_derivative a k (jet l f) s).congr_of_eventuallyEq
            (near.mono fun t ht => (ih l hl' t ht).symm)
        have hk : grad (jet l f) b k = 0 := hh.unique (hasDerivAt_const s (0 : ℝ))
        obtain ⟨c,hc⟩ := normal_multiple b (atPoint T b) _ hn h₁ h₂
        rw [hc, Pi.smul_apply, smul_eq_mul] at hk
        have hc0 := (mul_eq_zero.mp hk).resolve_right hd
        rw [hc0, zero_smul] at hc
        rw [jet, jet_diff]
        exact congrFun hc i
  apply homogeneous_faithful a f hf
  intro l
  have ha' : d (a k) ≠ 0 := by simpa [d, line, det_value] using ha
  simpa only [line, Function.update_eq_self] using van l.length l le_rfl (a k) ha'

def restriction (a : Point) (k : Ix) : Poly →ₐ[ℝ] Polynomial ℝ :=
  MvPolynomial.aeval (fun j => if j = k then Polynomial.X else Polynomial.C (a j))

lemma restriction_eval (a : Point) (k : Ix) (s : ℝ) (f : Poly) :
    Polynomial.eval s (restriction a k f) = eval (line a k s) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [restriction]
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul, eval_X]
    by_cases h : j = k
    · subst j; simp [restriction, line]
    · simp [restriction, line, h]

def cut (a : Point) (k : Ix) : Poly →ₐ[ℝ] RatFunc ℝ :=
  (IsScalarTower.toAlgHom ℝ (Polynomial ℝ) (RatFunc ℝ)).comp (restriction a k)

def Faithful (T : Field3) (φ : Poly →ₐ[ℝ] RatFunc ℝ) : Prop :=
  ∀ (p : Poly) {n : ℕ}, p.IsHomogeneous n → transport T p = 0 → φ p = 0 → p = 0

theorem faithful_cut (a : Point) (k : Ix) (T : Field3)
    (ha : (a ⨯₃ atPoint T a) k ≠ 0) : Faithful T (cut a k) := by
  intro p n hp ht hv
  apply transverse_ext a k T ha p hp ht
  have h : restriction a k p = 0 := by
    apply RatFunc.algebraMap_injective ℝ
    rw [map_zero]
    exact hv
  intro s
  rw [← restriction_eval, h, Polynomial.eval_zero]

theorem faithful_tangent (p : Poly) (a : Point) (ha : transverse p a ≠ 0) :
    ∃ φ : Poly →ₐ[ℝ] RatFunc ℝ, Faithful (tangent p) φ := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp ha
  exact ⟨cut a k, faithful_cut a k _ (by rw [tangent_value]; exact hk)⟩

end Heat.Normal
