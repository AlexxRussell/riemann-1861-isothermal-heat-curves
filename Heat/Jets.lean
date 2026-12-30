module

public import Heat.Ordinary
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.DotProduct

@[expose] public section

/-!
# A harmonic form on a transverse line

If the radial direction a and the tangent T(a) are independent, a homogeneous
harmonic polynomial that is constant along T is determined by its value and
one transverse derivative at a. The proof differentiates the two first-order
equations, then uses the trace of the Hessian to recover the last entry.
-/
noncomputable section
namespace Heat
open MvPolynomial Matrix

abbrev Word := List (Fin 3)
abbrev Field3 := Fin 3 → Poly

def jet : Word → Poly → Poly
  | [], f => f
  | i :: l, f => jet l (pderiv i f)

lemma mixed (i j : Fin 3) (p : Poly) :
    pderiv i (pderiv j p) = pderiv j (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [pderiv_C, pderiv_C, map_zero, map_zero]
  | add a b ha hb => simp only [map_add, ha, hb]
  | mul_X a k ha =>
    have vanish (r s : Fin 3) : pderiv r (pderiv s (X k : Poly)) = 0 := by
      by_cases e : k = s
      · subst k
        rw [pderiv_X_self, pderiv_one]
      · rw [pderiv_X_of_ne e, map_zero]
    simp only [pderiv_mul, map_add, vanish, ha]
    ring

lemma jet_diff (l : Word) (i : Fin 3) (p : Poly) :
    jet l (pderiv i p) = pderiv i (jet l p) := by
  induction l generalizing p with
  | nil => rfl
  | cons j l ih =>
    rw [jet, jet, mixed j i, ih]

lemma jet_add (l : Word) (p q : Poly) : jet l (p+q) = jet l p + jet l q := by
  induction l generalizing p q with
  | nil => rfl
  | cons i l ih => simp only [jet, map_add, ih]

lemma jet_sub (l : Word) (p q : Poly) : jet l (p-q) = jet l p - jet l q := by
  induction l generalizing p q with
  | nil => rfl
  | cons i l ih => simp only [jet, map_sub, ih]

lemma jet_nsmul (l : Word) (m : ℕ) (p : Poly) : jet l (m • p) = m • jet l p := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih => simp only [jet, map_nsmul, ih]

@[simp] lemma jet_zero (l : Word) : jet l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [jet, map_zero, ih]

lemma jet_lap (l : Word) (p : Poly) : jet l (lap p) = lap (jet l p) := by
  simp only [lap, jet_add, jet_diff]

/-- At the first nonvanishing order, differentiating the other factor
makes no contribution to the value of a product. -/
lemma first_product (a : Point) (l : Word) (q p : Poly)
    (h : ∀ k : Word, k.length < l.length → eval a (jet k p) = 0) :
    eval a (jet l (q*p)) = eval a q * eval a (jet l p) := by
  induction l generalizing q p with
  | nil => exact map_mul (eval a) _ _
  | cons i l ih =>
    have hq := ih (pderiv i q) p (fun k hk => h k (by simp only [List.length_cons]; omega))
    have hp := ih q (pderiv i p) (fun k hk => h (i::k) (by simpa using hk))
    rw [jet, pderiv_mul, jet_add, map_add, hq, hp, h l (by simp), mul_zero, zero_add, jet]

lemma homogeneous_faithful (a : Point) (p : Poly) {m : ℕ} (hp : p.IsHomogeneous m)
    (h : ∀ l, eval a (jet l p) = 0) : p = 0 := by
  induction m generalizing p with
  | zero =>
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
    have h0 : eval a p = 0 := h []
    rw [hp, eval_C] at h0
    rw [hp, h0, map_zero]
  | succ m ih =>
    have hd (i : Fin 3) : pderiv i p = 0 :=
      ih _ (show (pderiv i p).IsHomogeneous m from hp.pderiv) (fun l => h (i::l))
    have he := hp.sum_X_mul_pderiv
    simp only [hd, mul_zero, Finset.sum_const_zero, nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by exact_mod_cast Nat.succ_ne_zero m)

def atPoint (T : Field3) (a : Point) : Point := fun i => eval a (T i)

def transport (T : Field3) (f : Poly) : Poly :=
  T 0 * pderiv 0 f + T 1 * pderiv 1 f + T 2 * pderiv 2 f

lemma first_transport (a : Point) (l : Word) (f : Poly) (T : Field3) {m : ℕ}
    (eqn : transport T f = m • f)
    (low : ∀ k : Word, k.length ≤ l.length → eval a (jet k f) = 0) :
    atPoint T a ⬝ᵥ grad (jet l f) a = 0 := by
  have prod (i : Fin 3) := first_product a l (T i) (pderiv i f)
    (fun k hk => low (i::k) (by simpa using hk))
  have h := congrArg (fun p : Poly => eval a (jet l p)) eqn
  simp only [transport, jet_add, map_add, prod, jet_diff, jet_nsmul,
    map_nsmul, low l le_rfl, smul_zero] at h
  simpa only [atPoint, grad, dotProduct, Fin.sum_univ_three] using h

lemma normal_multiple (a b u : Point) (hn : a ⨯₃ b ≠ 0)
    (hu : a ⬝ᵥ u = 0) (hv : b ⬝ᵥ u = 0) :
    ∃ c : ℝ, u = c • (a ⨯₃ b) := by
  let n := a ⨯₃ b
  have nz : n ⬝ᵥ n ≠ 0 := mt dotProduct_self_eq_zero.mp hn
  have h : n ⨯₃ u = 0 := by
    dsimp only [n]
    rw [cross_cross_eq_smul_sub_smul, hu, hv, zero_smul, zero_smul, sub_zero]
  have e : (n ⬝ᵥ n) • u = (u ⬝ᵥ n) • n := by
    apply sub_eq_zero.mp
    rw [← cross_cross_eq_smul_sub_smul, h, map_zero, LinearMap.zero_apply]
  refine ⟨(n ⬝ᵥ n)⁻¹ * (u ⬝ᵥ n), ?_⟩
  change u = ((n ⬝ᵥ n)⁻¹ * (u ⬝ᵥ n)) • n
  rw [mul_smul, ← e, inv_smul_smul₀ nz]

lemma normal_zero (a b u : Point) (hn : a ⨯₃ b ≠ 0)
    (hu : a ⬝ᵥ u = 0) (hv : b ⬝ᵥ u = 0) (hw : (a ⨯₃ b) ⬝ᵥ u = 0) :
    u = 0 := by
  obtain ⟨c,rfl⟩ := normal_multiple a b u hn hu hv
  rw [dotProduct_smul] at hw
  have nz : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) ≠ 0 := mt dotProduct_self_eq_zero.mp hn
  have hc : c = 0 := (mul_eq_zero.mp hw).resolve_right nz
  rw [hc, zero_smul]

lemma hessian_zero (a b : Point) (rows : Fin 3 → Point) (hn : a ⨯₃ b ≠ 0)
    (hr : ∀ i, a ⬝ᵥ rows i = 0 ∧ b ⬝ᵥ rows i = 0)
    (sym : ∀ i j, rows i j = rows j i) (trace : ∑ i, rows i i = 0) :
    ∀ i, rows i = 0 := by
  choose c hc using fun i => normal_multiple a b (rows i) hn (hr i).1 (hr i).2
  let n := a ⨯₃ b
  intro i
  refine normal_zero a b _ hn (hr i).1 (hr i).2 ?_
  change ∑ j, n j * rows i j = 0
  calc
    _ = ∑ j, n i * rows j j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [sym i j, hc j]
      change n j * (c j * n i) = n i * (c j * n j)
      ring
    _ = 0 := by rw [← Finset.mul_sum, trace, mul_zero]

private lemma radial (f : Poly) {d : ℕ} (h : f.IsHomogeneous d) :
    transport X f = d • f := by
  simpa only [transport, Fin.sum_univ_three] using h.sum_X_mul_pderiv

/-- Two pieces of initial data determine a homogeneous harmonic function
transported by a polynomial vector field at any transverse mark. -/
theorem harmonic_rigidity (a : Point) (T : Field3) (f : Poly) {d : ℕ}
    (ha : a ⨯₃ atPoint T a ≠ 0) (hf : f.IsHomogeneous d)
    (ht : transport T f = 0) (hl : lap f = 0) (h0 : eval a f = 0)
    (h1 : (a ⨯₃ atPoint T a) ⬝ᵥ grad f a = 0) : f = 0 := by
  have ta : atPoint X a = a := by ext i; exact eval_X i
  have htg : transport T f = (0 : ℕ) • f := by rw [ht, zero_smul]
  have orth (l : Word) (low : ∀ k : Word, k.length ≤ l.length → eval a (jet k f) = 0) :
      a ⬝ᵥ grad (jet l f) a = 0 ∧ atPoint T a ⬝ᵥ grad (jet l f) a = 0 :=
    ⟨by simpa only [ta] using first_transport a l f X (radial _ hf) low,
     first_transport a l f T htg low⟩
  have van : ∀ m : ℕ, ∀ l : Word, l.length ≤ m → eval a (jet l f) = 0 := by
    intro m
    induction m with
    | zero =>
      intro l hl
      have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst l
      exact h0
    | succ m ih =>
      intro l bound
      cases l with
      | nil => exact h0
      | cons i l =>
        have enough : l.length ≤ m := by simpa using bound
        rw [jet, jet_diff]
        change grad (jet l f) a i = 0
        cases l with
        | nil =>
          have h := orth [] (fun k hk => ih k (hk.trans enough))
          have e := normal_zero _ _ _ ha h.1 h.2 h1
          exact congrFun e i
        | cons j l =>
          let rows := fun k : Fin 3 => grad (pderiv k (jet l f)) a
          have rowsOrth (k : Fin 3) : a ⬝ᵥ rows k = 0 ∧ atPoint T a ⬝ᵥ rows k = 0 := by
            have e := orth (k::l) (fun w hw => ih w (hw.trans enough))
            simpa only [jet, jet_diff] using e
          have sym (k h : Fin 3) : rows k h = rows h k := by
            exact congrArg (eval a) (mixed h k (jet l f))
          have tr : ∑ k, rows k k = 0 := by
            have eq : lap (jet l f) = 0 := by rw [← jet_lap, hl, jet_zero]
            simpa only [lap, map_add, map_zero, Fin.sum_univ_three, rows, grad] using congrArg (eval a) eq
          have hz := hessian_zero _ _ rows ha rowsOrth sym tr j
          rw [jet, jet_diff]
          exact congrFun hz i
  exact homogeneous_faithful a f hf fun l => van l.length l le_rfl

end Heat
