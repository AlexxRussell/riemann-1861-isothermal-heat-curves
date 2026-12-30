module

public import Heat.Normal.Split
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

/-! Constant directions annihilating polynomial expressions. -/

noncomputable section
namespace Heat.Normal
open MvPolynomial

variable {K : Type} [Field K]

def directional (u : Ix → K) (p : P K) : P K :=
  ∑ i, C (u i) * pderiv i p

def Fixed (u : Ix → K) (p : P K) : Prop := directional u p = 0

variable {u : Ix → K} {f g : P K}

lemma Fixed.const (u : Ix → K) (a : K) : Fixed u (C a) := by
  simp [Fixed, directional]

lemma Fixed.add (hf : Fixed u f) (hg : Fixed u g) : Fixed u (f + g) := by
  unfold Fixed directional at *
  rw [show (∑ i, C (u i) * pderiv i (f + g)) =
    (∑ i, C (u i) * pderiv i f) + ∑ i, C (u i) * pderiv i g by
      simp only [map_add,mul_add,Finset.sum_add_distrib],hf,hg,zero_add]

lemma dir_mul (u : Ix → K) (f g : P K) :
    directional u (f*g) = directional u f * g + f * directional u g := by
  rw [directional,directional,directional,Finset.sum_mul,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [pderiv_mul]
  ring

lemma Fixed.mul (hf : Fixed u f) (hg : Fixed u g) : Fixed u (f*g) := by
  unfold Fixed at *
  rw [dir_mul,hf,hg,mul_zero,zero_mul,zero_add]

lemma Fixed.scale (hf : Fixed u f) (a : K) : Fixed u (C a * f) :=
  (Fixed.const _ _).mul hf

lemma Fixed.pow (hf : Fixed u f) (n : ℕ) : Fixed u (f^n) := by
  induction n with
  | zero => simpa using Fixed.const u 1
  | succ n ih => rw [pow_succ]; exact ih.mul hf

lemma Fixed.cancel (hf : Fixed u (f*g)) (hg : Fixed u g) (hne : g ≠ 0) : Fixed u f := by
  unfold Fixed at *
  rw [dir_mul,hg,mul_zero,add_zero] at hf
  exact (mul_eq_zero.mp hf).resolve_right hne

lemma Fixed.sum {ι : Type} (s : Finset ι) (p : ι → P K) (h : ∀ i ∈ s, Fixed u (p i)) :
    Fixed u (∑ i ∈ s, p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Fixed,directional]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

lemma Fixed.cx_binary {u : Ix → ℂ} {A B : Poly} (ha : Fixed u (cx A)) (hb : Fixed u (cx B))
    (p : Polynomial ℝ) (m : ℕ) : Fixed u (cx (binaryEval p m A B)) := by
  simp only [binaryEval,cx,map_sum,map_mul,map_pow,map_C]
  apply Fixed.sum
  intro i _
  exact ((ha.pow i).mul (hb.pow _)).scale _

lemma Fixed.presentation {u : Ix → ℂ} {A B v q : Poly} (ha : Fixed u (cx A))
    (hb : Fixed u (cx B)) (hq : Fixed u (cx q)) {r : RatFunc ℝ} (h : Presentation A B v q r) :
    Fixed u (cx v) := by
  apply Fixed.cancel _ (ha.cx_binary hb _ _) (cx_ne h.den)
  rw [← map_mul,h.eqn,map_mul]
  exact hq.mul (ha.cx_binary hb _ _)

lemma affine_derivative {l : P K} (h : l.totalDegree = 1) (i : Ix) :
    pderiv i l = C ((pderiv i l).coeff 0) := by
  have hlin : (l - C (l.coeff 0)).IsHomogeneous 1 := by
    intro d hd
    have hn : d ≠ 0 := by
      rintro rfl
      exact hd (by simp)
    have hl : l.coeff d ≠ 0 := by simpa [coeff_C,hn] using hd
    have hle : d.degree ≤ 1 := (le_totalDegree (mem_support_iff.mpr hl)).trans_eq h
    have hzero : d.degree ≠ 0 := mt (Finsupp.degree_eq_zero_iff d).mp hn
    have e : d.degree = 1 := by omega
    simpa only [Finsupp.degree_eq_weight_one, Pi.one_def] using e
  have hd : (pderiv i (l - C (l.coeff 0))).IsHomogeneous 0 := hlin.pderiv
  rwa [map_sub,pderiv_C,sub_zero,← totalDegree_zero_iff_isHomogeneous,
    totalDegree_eq_zero_iff_eq_C] at hd

def constantDerivative (l : P K) : (Ix → K) →ₗ[K] K where
  toFun u := ∑ i, u i * (pderiv i l).coeff 0
  map_add' x y := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' c x := by simp only [Pi.smul_apply,RingHom.id_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

lemma fixed_affine {l : P K} (h : l.totalDegree = 1) (e : constantDerivative l u = 0) :
    Fixed u l := by
  change (∑ i, u i * (pderiv i l).coeff 0) = 0 at e
  unfold Fixed directional
  calc
    _ = C (∑ i, u i * (pderiv i l).coeff 0) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_mul,← affine_derivative h]
    _ = 0 := by rw [e,map_zero]

theorem two_affine (l k : P K) (hl : l.totalDegree = 1) (hk : k.totalDegree = 1) :
    ∃ u : Ix → K, u ≠ 0 ∧ Fixed u l ∧ Fixed u k := by
  let φ := (constantDerivative l).prod (constantDerivative k)
  have h : ¬ Function.Injective φ := by
    intro hi
    have e := LinearMap.finrank_le_finrank_of_injective hi
    simp [Ix, Module.finrank_prod] at e
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot'] at h
  push Not at h
  obtain ⟨u,he,hne⟩ := h
  exact ⟨u,hne,fixed_affine hl (congrArg Prod.fst he),fixed_affine hk (congrArg Prod.snd he)⟩

end Heat.Normal
