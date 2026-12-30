module

public import Heat.Helmholtz.RealizeConvolution

@[expose] public section

/-! A real point of a finitely generated ring carrying three commuting derivations. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

variable {m n k : ℕ} {C B D M : ℝ}

variable {A I : Type*} [CommRing A] {s : I → A} {a b : A}

structure Space (A : Type*) [CommRing A] where
  χ : A →+* ℝ
  D : Fin 3 → A →+ A
  mul : ∀ i a b, D i (a*b) = D i a * b + a * D i b
  commute : ∀ i j a, D i (D j a) = D j (D i a)

namespace Space

variable (E : Space A)

def word : List (Fin 3) → A → A
  | [],f => f
  | i :: w,f => word w (E.D i f)

lemma word_add (w : List (Fin 3)) (a b : A) : E.word w (a+b) = E.word w a + E.word w b := by
  induction w generalizing a b with
  | nil => rfl
  | cons i w ih => rw [word,word,word,map_add,ih]

lemma word_zero (w : List (Fin 3)) : E.word w 0 = 0 := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [word,map_zero,ih]

lemma word_perm {w v : List (Fin 3)} (h : w.Perm v) (a : A) : E.word w a = E.word v a := by
  induction h generalizing a with
  | nil => rfl
  | cons i _ ih => exact ih _
  | swap i j w => simp only [word,E.commute j i]
  | trans _ _ ih jh => exact (ih _).trans (jh _)

lemma constant (i : Fin 3) (n : ℤ) : E.D i (n : A) = 0 := by
  have h₁ : E.D i 1 = 0 := by
    have h := E.mul i 1 1
    rw [one_mul,mul_one,one_mul] at h
    exact add_eq_left.mp h.symm
  rw [←zsmul_one,map_zsmul,h₁,smul_zero]

end Space

end Realize

end Heat.Helmholtz.Rational
