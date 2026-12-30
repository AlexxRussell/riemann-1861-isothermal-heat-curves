module

public import Heat.Jets

@[expose] public section

/-!
# The inverse problem with fixed quartic Laplacian

Exactly two cases make the Jacobian constraint vacuous by dependence of the
two lower gradients. In all other cases the allowed affine fibre is empty or
has real dimension at most two. The two data are linear evaluations at one
point, chosen from the quartic alone.
-/

noncomputable section
namespace Heat
open MvPolynomial Matrix

def tangent (p : Poly) : Field3 :=
  (fun i => pderiv i p) ⨯₃ (fun i => pderiv i (lap p))

def transverse (p : Poly) (a : Point) : Point :=
  a ⨯₃ (grad p a ⨯₃ grad (lap p) a)

def traceData (p v : Poly) (a : Point) : ℝ × ℝ :=
  (eval a v, transverse p a ⬝ᵥ grad v a)

lemma tangent_transport (p v : Poly) :
    transport (tangent p) v = jac v p (lap p) := by
  simp only [transport, tangent, cross_apply, Fin.isValue, cons_val, jac]
  ring

lemma tangent_value (p : Poly) (a : Point) :
    atPoint (tangent p) a = grad p a ⨯₃ grad (lap p) a := by
  ext i
  fin_cases i <;> simp [atPoint, grad, tangent, cross_apply]

lemma hom_dot (f : Poly) (a : Point) {n : ℕ} (hf : f.IsHomogeneous n) :
    a ⬝ᵥ grad f a = (n : ℝ) * eval a f := by
  have ht := congrArg (eval a) hf.sum_X_mul_pderiv
  simpa only [dotProduct, grad, map_sum, map_mul, eval_X, map_natCast, nsmul_eq_mul] using ht

lemma formula_transverse {p : Poly} (hp : p.IsHomogeneous 4) (a : Point) :
    transverse p a =
      (2 * eval a (lap p)) • grad p a - (4 * eval a p) • grad (lap p) a := by
  have hq : (lap p).IsHomogeneous 2 := lap_homogeneous hp
  rw [transverse, cross_cross_eq_smul_sub_smul', dotProduct_comm (grad p a) a,
    hom_dot _ _ hp, hom_dot _ _ hq]
  norm_num

lemma proportional_zero (a : Point) (q f : Poly) {n : ℕ} (hf : f.IsHomogeneous n)
    (hq : eval a q ≠ 0) (h0 : eval a f = 0)
    (he : ∀ i, q * pderiv i f = (2 * pderiv i q) * f) : f = 0 := by
  apply homogeneous_faithful a f hf
  have van : ∀ m : ℕ, ∀ l : Word, l.length ≤ m → eval a (jet l f) = 0 := by
    intro m
    induction m with
    | zero =>
      intro l hl
      have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst l
      exact h0
    | succ m ih =>
      intro l hl
      cases l with
      | nil => exact h0
      | cons i l =>
        have bound : l.length ≤ m := by simpa using hl
        have e := congrArg (fun p : Poly => eval a (jet l p)) (he i)
        have left := first_product a l q (pderiv i f) (fun k hk => ih (i::k)
          (by simp only [List.length_cons]; omega))
        have right := first_product a l (2*pderiv i q) f
          (fun k hk => ih k ((Nat.le_of_lt hk).trans bound))
        rw [left, right, ih l bound, mul_zero] at e
        exact (mul_eq_zero.mp e).resolve_left hq
  exact fun l => van l.length l le_rfl

/-- The exceptional locus needs no choice of generic coordinates. -/
def dependentQuartic (p : Poly) : Prop :=
  lap p = 0 ∨ ∃ c : ℝ, p = C c * lap p ^ 2

theorem no_transverse {p : Poly} (hp : p.IsHomogeneous 4)
    (h : ∀ a, transverse p a = 0) : dependentQuartic p := by
  by_cases hq : lap p = 0
  · exact Or.inl hq
  have hget : ∃ a, eval a (lap p) ≠ 0 := by
    by_contra! hn
    apply hq
    rw [MvPolynomial.funext_iff]
    simpa using hn
  obtain ⟨a,ha⟩ := hget
  have he (i : Fin 3) : lap p * pderiv i p = (2 * pderiv i (lap p)) * p := by
    rw [MvPolynomial.funext_iff]
    intro x
    have hx := congrFun ((formula_transverse hp x).symm.trans (h x)) i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, grad] at hx
    simp only [map_mul, map_ofNat]
    linarith only [hx]
  let c := eval a p / (eval a (lap p))^2
  refine Or.inr ⟨c, sub_eq_zero.mp ?_⟩
  have hm : (lap p).IsHomogeneous 2 := lap_homogeneous hp
  have hc : (C c * lap p ^ 2).IsHomogeneous 4 := (hm.pow 2).C_mul c
  apply proportional_zero a (lap p) _ (hp.sub hc) ha
  · simp only [map_sub, map_mul, eval_C, map_pow, c]
    rw [div_mul_cancel₀ _ (pow_ne_zero _ ha), sub_self]
  · intro i
    rw [map_sub, mul_sub, he, pderiv_C_mul, pderiv_pow]
    norm_num
    ring

theorem dependent_stays (p v : Poly) (h : dependentQuartic p) (hv : lap v = p) :
    stays v := by
  rw [stays_iff, hv]
  rcases h with hq | ⟨c,hc⟩
  · rw [hq]
    simp [jac]
  · generalize eq : lap p = q at hc ⊢
    rw [hc]
    simp only [jac, pderiv_C_mul, pderiv_pow]
    norm_num
    ring

/-- For a fixed quartic, agreement at one transverse mark on a value and a
directional derivative is enough. The recovered polynomial is unique globally. -/
theorem trace_injective (p : Poly) (a : Point) (ha : transverse p a ≠ 0)
    (v w : Poly) (hv : v.IsHomogeneous 6) (hw : w.IsHomogeneous 6)
    (hv₁ : lap v = p) (hw₁ : lap w = p) (hv₂ : stays v) (hw₂ : stays w)
    (he : traceData p v a = traceData p w a) : v = w := by
  have tv : transport (tangent p) v = 0 := by
    rw [tangent_transport, ← hv₁]
    exact (stays_iff v).mp hv₂
  have tw : transport (tangent p) w = 0 := by
    rw [tangent_transport, ← hw₁]
    exact (stays_iff w).mp hw₂
  apply sub_eq_zero.mp
  refine harmonic_rigidity a (tangent p) _ ?_ (hv.sub hw) ?_ ?_ ?_ ?_
  · rwa [tangent_value]
  · rw [show transport (tangent p) (v-w) =
        transport (tangent p) v - transport (tangent p) w from by
          simp only [transport, map_sub, mul_sub]; abel, tv, tw, sub_zero]
  · have eq : lap (v-w) = lap v - lap w := by
      simp only [lap, map_sub]
      abel
    rw [eq, hv₁, hw₁, sub_self]
  · rw [map_sub, sub_eq_zero]
    exact congrArg Prod.fst he
  · have eq : grad (v-w) a = grad v a - grad w a := by
      ext i
      simp [grad]
    rw [eq, dotProduct_sub, sub_eq_zero, tangent_value]
    exact congrArg Prod.snd he

theorem quartic_dichotomy (p : Poly) (hp : p.IsHomogeneous 4) :
    (dependentQuartic p ∧ ∀ v, lap v = p → stays v) ∨
    (∃ a : Point, transverse p a ≠ 0 ∧ ∀ v w : Poly,
      v.IsHomogeneous 6 → w.IsHomogeneous 6 → lap v = p → lap w = p →
      stays v → stays w → traceData p v a = traceData p w a → v = w) := by
  by_cases h : ∃ a, transverse p a ≠ 0
  · obtain ⟨a,ha⟩ := h
    exact Or.inr ⟨a,ha,trace_injective p a ha⟩
  · push Not at h
    have d := no_transverse hp h
    exact Or.inl ⟨d, fun v => dependent_stays p v d⟩

end Heat
