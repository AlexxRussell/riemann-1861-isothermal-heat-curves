module

public import Heat.Helmholtz.ShapeTheorem
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section

/-! A common rational formula in prescribed state coordinates. Its denominator is nonzero at every mark in the family. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

variable {R : Type*} [CommRing R] {Ω I : Type*}
  {τ : Ω → R →+* ℝ} {s : I → R} {f g h : R}

abbrev Poly (I : Type*) := MvPolynomial I ℤ

def applyAt (s : I → R) : Poly I →+* R := (MvPolynomial.aeval s).toRingHom

@[simp] lemma applyAt_X (s : I → R) (i : I) : applyAt s (MvPolynomial.X i) = s i :=
  MvPolynomial.aeval_X _ _

def Good (τ : Ω → R →+* ℝ) (f : R) := ∀ x, τ x f ≠ 0

lemma Good.mul (hf : Good τ f) (hg : Good τ g) : Good τ (f*g) :=
  fun x => by rw [map_mul];exact mul_ne_zero (hf x) (hg x)

lemma good_one (τ : Ω → R →+* ℝ) : Good τ 1 := fun x => by rw [map_one];exact one_ne_zero

def Known (τ : Ω → R →+* ℝ) (s : I → R) (f : R) :=
  ∃ d n : Poly I, Good τ (applyAt s d) ∧ applyAt s d * f = applyAt s n

lemma Known.poly (p : Poly I) : Known τ s (applyAt s p) :=
  ⟨1,p,by rw [map_one];exact good_one _,by rw [map_one,one_mul]⟩

lemma Known.coord (i : I) : Known τ s (s i) := by
  simpa only [applyAt_X] using (Known.poly (τ:=τ) (s:=s) (MvPolynomial.X i))

lemma Known.zero : Known τ s 0 := by
  simpa only [map_zero] using (Known.poly (τ:=τ) (s:=s) 0)

lemma Known.one : Known τ s 1 := by
  simpa only [map_one] using (Known.poly (τ:=τ) (s:=s) 1)

lemma Known.nat (n : ℕ) : Known τ s (n : R) := by
  simpa only [map_natCast] using (Known.poly (τ:=τ) (s:=s) (n : Poly I))

lemma Known.two : Known τ s 2 := by
  simpa only [Nat.cast_ofNat] using (Known.nat (τ:=τ) (s:=s) 2)

lemma Known.add (hf : Known τ s f) (hg : Known τ s g) : Known τ s (f+g) := by
  obtain ⟨a,b,ha,hb⟩ := hf
  obtain ⟨c,d,hc,hd⟩ := hg
  refine ⟨a*c,b*c+a*d,by rw [map_mul];exact ha.mul hc,?_⟩
  simp only [map_add,map_mul]
  linear_combination applyAt s c * hb + applyAt s a * hd

lemma Known.neg (hf : Known τ s f) : Known τ s (-f) := by
  obtain ⟨a,b,ha,hb⟩ := hf
  exact ⟨a,-b,ha,by rw [mul_neg,hb,map_neg]⟩

lemma Known.sub (hf : Known τ s f) (hg : Known τ s g) : Known τ s (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma Known.mul (hf : Known τ s f) (hg : Known τ s g) : Known τ s (f*g) := by
  obtain ⟨a,b,ha,hb⟩ := hf
  obtain ⟨c,d,hc,hd⟩ := hg
  exact ⟨a*c,b*d,by rw [map_mul];exact ha.mul hc,by rw [map_mul,map_mul,mul_mul_mul_comm,hb,hd]⟩

lemma Known.pow (hf : Known τ s f) (n : ℕ) : Known τ s (f^n) := by
  induction n with
  | zero => rw [pow_zero];exact Known.one
  | succ n ih => rw [pow_succ];exact ih.mul hf

lemma Known.sum {J : Type*} [Fintype J] {u : J → R} (hu : ∀ j, Known τ s (u j)) :
    Known τ s (∑ j, u j) := by
  classical
  generalize (Finset.univ : Finset J) = F
  induction F using Finset.induction_on with
  | empty => rw [Finset.sum_empty];exact Known.zero
  | @insert j F hj ih => rw [Finset.sum_insert hj];exact (hu j).add ih

lemma Known.cancel (hf : Known τ s f) (hn : Good τ f) (hg : Known τ s (f*g)) :
    Known τ s g := by
  obtain ⟨a,b,ha,hb⟩ := hf
  obtain ⟨c,d,hc,hd⟩ := hg
  have he : Good τ (applyAt s b) := hb ▸ ha.mul hn
  refine ⟨b*c,a*d,by rw [map_mul];exact he.mul hc,?_⟩
  rw [map_mul,map_mul,← hb]
  linear_combination applyAt s a * hd

end Heat.Helmholtz.Rational
