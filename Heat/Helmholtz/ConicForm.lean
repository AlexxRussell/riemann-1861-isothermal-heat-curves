module

public import Heat.Helmholtz.ConicComplete
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Degree.Support

@[expose] public section

/-! Each homogeneous jet acts linearly on polynomials in the null parameter. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


abbrev RingC := Polynomial ℂ

variable {p : Point} {d i : ℕ} {f g : germs p} {P : RingC}

def form (d : ℕ) (f : germs p) : RingC →ₗ[ℂ] ℂ :=
  Polynomial.lsum fun i => LinearMap.toSpanSingleton ℂ ℂ (moment d f i)

lemma form_X (d : ℕ) (f : germs p) (i : ℕ) : form d f (Polynomial.X ^ i) = moment d f i := by
  rw [X_pow_eq_monomial]
  change Polynomial.sum (monomial i (1:ℂ)) (fun j c => c * moment d f j) = _
  rw [sum_monomial_index (n := i) (1:ℂ) (fun j c => c * moment d f j) (zero_mul _),one_mul]

lemma form_C (d : ℕ) (f : germs p) (r : ℂ) (P : RingC) :
    form d f (C r * P) = r * form d f P := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

lemma form_eq (d : ℕ) (f : germs p) (P : RingC) :
    form d f P = ∑ i ∈ P.support, P.coeff i * moment d f i := rfl

lemma form_zero (hf : f ∈ vanish p d) (P : RingC) : form d f P = 0 := by
  simp only [form_eq,moment_zero hf,mul_zero,Finset.sum_const_zero]

lemma form_add (d : ℕ) (f g : germs p) (P : RingC) :
    form d (f+g) P = form d f P + form d g P := by
  simp only [form_eq,moment_add,mul_add,Finset.sum_add_distrib]

lemma form_mul (d : ℕ) (f : germs p) (hg : ∀ k < d, g ∈ vanish p k) (P : RingC) :
    form d (f*g) P = ev f * form d g P := by
  simp only [form_eq,moment_mul d f hg,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma form_sum {ι : Type*} [Fintype ι] (d : ℕ) (A : ι → germs p) (P : RingC) :
    form d (∑ i, A i) P = ∑ i, form d (A i) P := by
  let L : germs p →+ ℂ := AddMonoidHom.mk' (fun f => form d f P) (fun f g => form_add d f g P)
  exact map_sum L A _

end Heat.Helmholtz.Conic
