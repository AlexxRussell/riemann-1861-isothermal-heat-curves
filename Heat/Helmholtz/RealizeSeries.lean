module

public import Heat.Helmholtz.RealizeBounds

@[expose] public section

/-! Build a real formal multilinear series whose mixed derivatives are the prescribed words. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

variable {m n k : ℕ} {C B D M : ℝ}

variable {A I : Type*} [CommRing A] {s : I → A} {a b : A}

variable {E : Space A}

abbrev Word (n : ℕ) := Fin n → Fin 3

def monomial (u : Word n) : ContinuousMultilinearMap ℝ (fun _ : Fin n => Point) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
    (fun i => ContinuousLinearMap.proj (u i))

lemma monomial_apply (u : Word n) (v : Fin n → Point) :
    monomial u v = ∏ i, v i (u i) := rfl

lemma monomial_bound (u : Word n) : ‖monomial u‖ ≤ 1 := by
  apply ContinuousMultilinearMap.opNorm_le_bound zero_le_one
  intro v
  rw [one_mul,monomial_apply,norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => norm_le_pi_norm (v i) (u i)

lemma monomial_axis (u t : Word n) : monomial u (axis ∘ t) = if u = t then 1 else 0 := by
  rw [monomial_apply]
  split_ifs with h
  · subst t
    simp [axis]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ i) (Pi.single_eq_of_ne hi _)

def coefficient (E : Space A) (a : A) (u : Word n) :=
  E.χ (E.word (List.ofFn u) a) / n.factorial

def series (E : Space A) (a : A) : FormalMultilinearSeries ℝ Point ℝ :=
  fun n => ∑ u : Word n, coefficient E a u • monomial u

lemma series_axis (E : Space A) (a : A) (t : Word n) :
    series E a n (axis ∘ t) = coefficient E a t := by
  simp [series,monomial_axis]

end Realize

end Heat.Helmholtz.Rational
