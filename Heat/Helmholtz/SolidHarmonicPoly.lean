module

public import Heat.Ordinary
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! Almansi harmonic decomposition of homogeneous polynomials in three real variables:
every `p ∈ Form n` decomposes uniquely as `∑_{2j ≤ n} r^{2j} * h_{n - 2j}` with
`h_{n - 2j} ∈ Form (n - 2j)` harmonic (`lap h = 0`), via the positive-definite apolar
pairing making `r² ·` adjoint to `lap`. -/

noncomputable section
namespace Heat.Helmholtz.SolidHarmonic
open MvPolynomial BigOperators
open scoped Matrix

/-- The squared Euclidean radius polynomial `x₀² + x₁² + x₂²`. -/
def r2 : Poly := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2

lemma r2_hom : r2.IsHomogeneous 2 := by
  unfold r2
  exact ((isHomogeneous_X ℝ (0 : Fin 3)).pow 2 |>.add
    ((isHomogeneous_X ℝ (1 : Fin 3)).pow 2)).add
    ((isHomogeneous_X ℝ (2 : Fin 3)).pow 2)

lemma r2_ne_zero : r2 ≠ 0 := by
  intro h
  have := congrArg (eval ![1, 0, 0]) h
  simp [r2] at this

lemma realize_r2 (x : Point) : realize r2 x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  simp [realize, r2]

/-- Multi-index factorial `α₀! α₁! α₂!`. -/
def mfact (α : Index) : ℕ :=
  (α 0).factorial * (α 1).factorial * (α 2).factorial

lemma mfact_pos (α : Index) : 0 < mfact α := by
  unfold mfact; positivity

/-- The apolar (Bombieri) inner product on `Poly`: `∑_α α! p_α q_α`. -/
def apolar (p q : Poly) : ℝ :=
  ∑ α ∈ p.support ∪ q.support, (mfact α : ℝ) * p.coeff α * q.coeff α

lemma apolar_comm (p q : Poly) : apolar p q = apolar q p := by
  unfold apolar
  rw [Finset.union_comm]
  refine Finset.sum_congr rfl fun α _ => by ring

lemma apolar_self_nonneg (p : Poly) : 0 ≤ apolar p p := by
  unfold apolar
  refine Finset.sum_nonneg fun α _ => ?_
  have hf : (0 : ℝ) ≤ (mfact α : ℝ) := by exact_mod_cast (mfact_pos α).le
  nlinarith [sq_nonneg (p.coeff α)]

lemma apolar_self_eq_zero {p : Poly} (h : apolar p p = 0) : p = 0 := by
  ext α
  by_contra hne
  have hm : α ∈ p.support ∪ p.support := Finset.mem_union_left _ (mem_support_iff.mpr hne)
  have hterm : (mfact α : ℝ) * p.coeff α * p.coeff α = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun β _ => by
      have hf : (0 : ℝ) ≤ (mfact β : ℝ) := by exact_mod_cast (mfact_pos β).le
      nlinarith [sq_nonneg (p.coeff β)]).mp h α hm
  have hf : (mfact α : ℝ) ≠ 0 := by exact_mod_cast (mfact_pos α).ne'
  rcases mul_eq_zero.mp hterm with h1 | h2
  · rcases mul_eq_zero.mp h1 with h3 | h4
    · exact hf h3
    · exact hne h4
  · exact hne h2

lemma apolar_add_left (p q r : Poly) : apolar (p + q) r = apolar p r + apolar q r := by
  let s := p.support ∪ q.support ∪ r.support
  have hsub1 : (p + q).support ⊆ p.support ∪ q.support := support_add
  have heq : ∀ a : Poly, a.support ⊆ s →
      apolar a r = ∑ α ∈ s, (mfact α : ℝ) * a.coeff α * r.coeff α := fun a ha => by
    unfold apolar
    refine Finset.sum_subset (Finset.union_subset ha Finset.subset_union_right) fun α _ hα => ?_
    have hr : α ∉ r.support := fun h => hα (Finset.mem_union_right _ h)
    rw [notMem_support_iff.mp hr]; ring
  rw [heq (p + q) (hsub1.trans Finset.subset_union_left),
    heq p (Finset.subset_union_left.trans Finset.subset_union_left),
    heq q (Finset.subset_union_right.trans Finset.subset_union_left),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hc : (p + q).coeff α = p.coeff α + q.coeff α := by
    change lcoeff ℝ α (p + q) = lcoeff ℝ α p + lcoeff ℝ α q
    exact map_add _ _ _
  rw [hc]; ring

lemma apolar_add_right (p q r : Poly) : apolar p (q + r) = apolar p q + apolar p r := by
  rw [apolar_comm, apolar_add_left, apolar_comm q p, apolar_comm r p]

lemma mfact_add_single (β : Index) (i : Fin 3) :
    mfact (β + Finsupp.single i 1) = (β i + 1) * mfact β := by
  fin_cases i <;> simp [mfact, Nat.factorial_succ] <;> ring

lemma coeff_pderiv_eq (i : Fin 3) (p : Poly) (β : Index) :
    (pderiv i p).coeff β = ((β i + 1 : ℕ) : ℝ) * p.coeff (β + Finsupp.single i 1) := by
  induction p using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [pderiv_monomial, coeff_monomial, coeff_monomial]
    by_cases h : α = β + Finsupp.single i 1
    · subst h
      have hsub : β + Finsupp.single i 1 - Finsupp.single i 1 = β := by simp
      simp [hsub, mul_comm]
    · simp only [ite_eq_right (Ne.symm h), mul_zero]
      by_cases h0 : α i = 0
      · simp [h0]
      · have hne : α - Finsupp.single i 1 ≠ β := by
          intro he; apply h
          ext j
          have := congrArg (fun d : Index => d j) he
          by_cases hj : j = i
          · subst hj
            simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at this
            change α j = β j + (Finsupp.single j 1) j
            rw [Finsupp.single_eq_same]; omega
          · simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hj,
              Nat.sub_zero] at this
            change α j = β j + (Finsupp.single i 1) j
            rw [Finsupp.single_eq_of_ne hj, Nat.add_zero]
            exact this
        simp [hne.symm]
  | add p q hp hq =>
    have h1 : (pderiv i (p + q)).coeff β = (pderiv i p).coeff β + (pderiv i q).coeff β := by
      rw [map_add]; exact map_add (lcoeff ℝ β) _ _
    have h2 : (p + q).coeff (β + Finsupp.single i 1) =
        p.coeff (β + Finsupp.single i 1) + q.coeff (β + Finsupp.single i 1) :=
      map_add (lcoeff ℝ _) _ _
    rw [h1, h2, hp, hq]; ring

/-- `X i ·` is adjoint to `pderiv i` under the apolar inner product. -/
lemma apolar_X_mul (i : Fin 3) (p q : Poly) :
    apolar (X i * p) q = apolar p (pderiv i q) := by
  have hmon (β : Index) (c : ℝ) :
      apolar (X i * monomial β c) q = apolar (monomial β c) (pderiv i q) := by
    have hmul : X i * monomial β c = monomial (β + Finsupp.single i 1) c := by
      rw [X, monomial_mul_monomial, one_mul, add_comm]
    rw [hmul]
    have hl : apolar (monomial (β + Finsupp.single i 1) c) q =
        (mfact (β + Finsupp.single i 1) : ℝ) * c * q.coeff (β + Finsupp.single i 1) := by
      unfold apolar
      rw [Finset.sum_eq_single (β + Finsupp.single i 1)]
      · simp
      · intro α _ hne; simp only [coeff_monomial, ite_eq_right hne, mul_zero, zero_mul]
      · intro hnot
        have : (monomial (β + Finsupp.single i 1) c).coeff (β + Finsupp.single i 1) = 0 :=
          notMem_support_iff.mp fun hm => hnot (Finset.mem_union_left _ hm)
        simp only [coeff_monomial, ↓reduceIte] at this
        simp [this]
    have hr : apolar (monomial β c) (pderiv i q) =
        (mfact β : ℝ) * c * (pderiv i q).coeff β := by
      unfold apolar
      rw [Finset.sum_eq_single β]
      · simp
      · intro α _ hne; simp only [coeff_monomial, ite_eq_right hne, mul_zero, zero_mul]
      · intro hnot
        have : (monomial β c).coeff β = 0 :=
          notMem_support_iff.mp fun hm => hnot (Finset.mem_union_left _ hm)
        simp only [coeff_monomial, ↓reduceIte] at this
        simp [this]
    rw [hl, hr, mfact_add_single, coeff_pderiv_eq]
    push_cast; ring
  induction p using MvPolynomial.induction_on' with
  | monomial β c => exact hmon β c
  | add p₁ p₂ h₁ h₂ => rw [mul_add, apolar_add_left, apolar_add_left, h₁, h₂]

lemma apolar_r2_mul (q p : Poly) : apolar (r2 * q) p = apolar q (lap p) := by
  have hsq (i : Fin 3) : apolar (X i ^ 2 * q) p = apolar q (pderiv i (pderiv i p)) := by
    rw [sq, mul_assoc, apolar_X_mul, apolar_X_mul]
  unfold r2 lap
  rw [add_mul, add_mul, apolar_add_left, apolar_add_left,
    apolar_add_right, apolar_add_right, hsq 0, hsq 1, hsq 2]

/-- Linear map `lap : Form n →ₗ[ℝ] Form (n - 2)`. -/
def lapL (n : ℕ) : Form n →ₗ[ℝ] Form (n - 2) where
  toFun p := ⟨lap p.1, by simpa [Nat.sub_sub] using lap_homogeneous p.2⟩
  map_add' p q := Subtype.ext (lap_add p.1 q.1)
  map_smul' c p := Subtype.ext (lap_smul c p.1)

/-- Linear map `r² · : Form (n - 2) →ₗ[ℝ] Form n`. -/
def mulR2 (n : ℕ) (hn : 2 ≤ n) : Form (n - 2) →ₗ[ℝ] Form n where
  toFun q := ⟨r2 * q.1, by
    have := r2_hom.mul q.2
    rwa [show 2 + (n - 2) = n by omega] at this⟩
  map_add' p q := Subtype.ext (mul_add r2 p.1 q.1)
  map_smul' c p := Subtype.ext (mul_smul_comm c r2 p.1)

/-- Harmonic homogeneous polynomials of degree `l`. -/
def Harm (l : ℕ) := LinearMap.ker (lapL l)

lemma mem_harm_iff {l : ℕ} {p : Form l} : p ∈ Harm l ↔ lap p.1 = 0 := by
  simp [Harm, lapL, Subtype.ext_iff]

lemma mulR2_injective (n : ℕ) (hn : 2 ≤ n) : Function.Injective (mulR2 n hn) := by
  intro p q h
  exact Subtype.ext (mul_left_cancel₀ r2_ne_zero (congrArg Subtype.val h))

/-- `Form n = Harm n ⊕ r² · Form (n - 2)` for every `n ≥ 2`. -/
lemma split_form (n : ℕ) (hn : 2 ≤ n) (p : Form n) :
    ∃ (h : Form n) (q : Form (n - 2)), h ∈ Harm n ∧ p = h + mulR2 n hn q := by
  let L : Form (n - 2) →ₗ[ℝ] Form (n - 2) := (lapL n).comp (mulR2 n hn)
  have hL_inj : Function.Injective L := by
    intro q₁ q₂ h
    have hz : L (q₁ - q₂) = 0 := by rw [map_sub, h, sub_self]
    have hap : apolar (r2 * (q₁ - q₂).1) (r2 * (q₁ - q₂).1) = 0 := by
      rw [apolar_r2_mul]
      have : lap (r2 * (q₁ - q₂).1) = 0 := congrArg Subtype.val hz
      rw [this]; unfold apolar; refine Finset.sum_eq_zero fun α _ => ?_
      change (mfact α : ℝ) * (q₁ - q₂).1.coeff α * (lcoeff ℝ α 0) = 0
      simp
    have hr := apolar_self_eq_zero hap
    have hq := mul_left_cancel₀ r2_ne_zero (by rwa [mul_zero] : r2 * (q₁ - q₂).1 = r2 * 0)
    exact sub_eq_zero.mp (Subtype.ext hq)
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp hL_inj
  obtain ⟨q, hq⟩ := hL_surj (lapL n p)
  refine ⟨p - mulR2 n hn q, q, ?_, by abel⟩
  rw [Harm, LinearMap.mem_ker, map_sub]
  change lapL n p - L q = 0
  rw [hq, sub_self]

lemma split_form_unique (n : ℕ) (hn : 2 ≤ n) {h₁ h₂ : Form n} {q₁ q₂ : Form (n - 2)}
    (hh₁ : h₁ ∈ Harm n) (hh₂ : h₂ ∈ Harm n)
    (he : h₁ + mulR2 n hn q₁ = h₂ + mulR2 n hn q₂) : h₁ = h₂ ∧ q₁ = q₂ := by
  have hd : lapL n (h₁ + mulR2 n hn q₁) = lapL n (h₂ + mulR2 n hn q₂) := congrArg (lapL n) he
  rw [map_add, map_add, LinearMap.mem_ker.mp hh₁, LinearMap.mem_ker.mp hh₂,
    zero_add, zero_add] at hd
  have hq : q₁ = q₂ := by
    have hz : lap (r2 * (q₁ - q₂).1) = 0 := by
      have := congrArg Subtype.val hd
      change lap (r2 * q₁.1) = lap (r2 * q₂.1) at this
      change lap (r2 * (q₁.1 - q₂.1)) = 0
      rw [mul_sub, show lap (r2 * q₁.1 - r2 * q₂.1) = lap (r2 * q₁.1) - lap (r2 * q₂.1) by
        rw [sub_eq_add_neg, lap_add, ← neg_one_smul ℝ (r2 * q₂.1), lap_smul, neg_one_smul,
          ← sub_eq_add_neg]]
      exact sub_eq_zero.mpr this
    have hap : apolar (r2 * (q₁ - q₂).1) (r2 * (q₁ - q₂).1) = 0 := by
      rw [apolar_r2_mul, hz]; unfold apolar; refine Finset.sum_eq_zero fun α _ => ?_
      change (mfact α : ℝ) * (q₁ - q₂).1.coeff α * (lcoeff ℝ α 0) = 0
      simp
    have hr := apolar_self_eq_zero hap
    exact sub_eq_zero.mp (Subtype.ext (mul_left_cancel₀ r2_ne_zero
      (by rwa [mul_zero] : r2 * (q₁ - q₂).1 = r2 * 0)))
  subst hq
  exact ⟨add_right_cancel he, rfl⟩

/-- Homogeneity of `r2 ^ j * h`. -/
lemma r2_pow_mul_hom (j : ℕ) {l : ℕ} {h : Poly} (hh : h.IsHomogeneous l) :
    (r2 ^ j * h).IsHomogeneous (2 * j + l) := by
  have : (r2 ^ j).IsHomogeneous (2 * j) := r2_hom.pow j
  exact this.mul hh

lemma eq_C_of_hom_zero {p : Poly} (hp : p.IsHomogeneous 0) : p = C (p.coeff 0) := by
  ext α
  by_cases hα : α = 0
  · subst hα; simp [coeff_C]
  · rw [coeff_C, ite_eq_right hα]
    by_contra hne
    have hdeg := hp hne
    have h0 : α = 0 := by
      ext i
      have hle : α i ≤ α.sum (fun _ e => e) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
        exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have hsum : α.sum (fun _ e => e) = 0 := by simpa [Finsupp.weight_apply] using hdeg
      change α i = 0
      omega
    exact hα h0

/-- Almansi decomposition: every `p ∈ Form n` is written as
`∑ j ∈ Finset.range (n / 2 + 1), r2 ^ j * h j` with each `h j` homogeneous harmonic
of degree `n - 2 * j`. -/
theorem almansi_exists (n : ℕ) (p : Form n) :
    ∃ h : ℕ → Poly,
      (∀ j, (h j).IsHomogeneous (n - 2 * j) ∧ lap (h j) = 0) ∧
      p.1 = ∑ j ∈ Finset.range (n / 2 + 1), r2 ^ j * h j := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : 2 ≤ n
    · obtain ⟨h0, q, hh0, he⟩ := split_form n hn p
      obtain ⟨hq_fam, hq_hom, hq_eq⟩ := ih (n - 2) (by omega) q
      refine ⟨fun j => if j = 0 then h0.1 else hq_fam (j - 1), ?_, ?_⟩
      · intro j
        by_cases hj : j = 0
        · subst hj; exact ⟨h0.2, mem_harm_iff.mp hh0⟩
        · simp only [hj, ↓reduceIte]
          have hdeg : n - 2 - 2 * (j - 1) = n - 2 * j := by omega
          simpa [hdeg] using hq_hom (j - 1)
      · have hval := congrArg Subtype.val he
        change p.1 = h0.1 + r2 * q.1 at hval
        rw [hval, hq_eq]
        have hlen : n / 2 + 1 = (n - 2) / 2 + 1 + 1 := by omega
        rw [hlen]
        conv_rhs => rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero,
          and_false, Nat.add_sub_cancel]
        rw [add_comm (h0.1), Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [pow_succ']; ring
    · have h0 : n / 2 = 0 := by omega
      have hlap : lap p.1 = 0 := by
        have : n = 0 ∨ n = 1 := by omega
        rcases this with rfl | rfl
        · rw [eq_C_of_hom_zero p.2]; simp [lap]
        · unfold lap
          have hpd (i : Fin 3) : pderiv i (pderiv i p.1) = 0 := by
            have h0' : (pderiv i p.1).IsHomogeneous 0 := by simpa using p.2.pderiv (i := i)
            rw [eq_C_of_hom_zero h0']; simp
          simp [hpd]
      refine ⟨fun j => if j = 0 then p.1 else 0, fun j => ⟨?_, ?_⟩, by simp [h0]⟩
      · by_cases hj : j = 0
        · subst hj; exact p.2
        · simp [hj, isHomogeneous_zero]
      · by_cases hj : j = 0
        · subst hj; simpa using hlap
        · simp [hj, lap]

end Heat.Helmholtz.SolidHarmonic
