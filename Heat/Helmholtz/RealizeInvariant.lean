module

public import Heat.Helmholtz.RealizeTransfer

@[expose] public section

/-! It is enough to check closure under coordinate derivatives on a finite generating tuple. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

open Null (germs)
open Line (evaluate)
variable {Ω I J : Type*} {p : Ω → Point} {o : Point} {s : I → Batch p}
  {f g : Batch p} {i : Fin 3}

lemma d_integer (p : Ω → Point) (i : Fin 3) (n : ℤ) : d i (n : Batch p) = 0 := by
  have he := walk_z (Pi.single i 1 : Fin 3 → Batch p) n
  rw [walk,single_one_dotProduct] at he
  exact he

lemma polynomial_mem (A : Subring (Batch p)) {t : J → Batch p}
    (h : ∀ j, t j ∈ A) (q : Poly J) : applyAt t q ∈ A := by
  induction q using MvPolynomial.induction_on with
  | C n => rw [applyAt_C];exact intCast_mem A n
  | add f g hf hg => rw [map_add];exact A.add_mem hf hg
  | mul_X f j hf => rw [map_mul,applyAt_X];exact A.mul_mem hf (h j)

lemma derivative_mem (A : Subring (Batch p)) {t : J → Batch p}
    (h : ∀ j, t j ∈ A) (hd : ∀ j, d i (t j) ∈ A) (q : Poly J) :
    d i (applyAt t q) ∈ A := by
  induction q using MvPolynomial.induction_on with
  | C n => rw [applyAt_C,d_integer];exact A.zero_mem
  | add f g hf hg => rw [map_add,d_add];exact A.add_mem hf hg
  | mul_X f j hf =>
    rw [map_mul,applyAt_X,d_mul]
    exact A.add_mem (A.mul_mem hf (h j)) (A.mul_mem (polynomial_mem A h f) (hd j))

lemma invariant_of (h : ∀ i j, d i (s j) ∈ algebra s) : Invariant s := by
  intro i f hf
  obtain ⟨q,rfl⟩ := hf
  exact derivative_mem _ (coord s) (h i) q

lemma inverse_grad {A : Subring (Batch p)} (he : f*g = 1)
    (hg : g ∈ A) (hd : d i f ∈ A) : d i g ∈ A := by
  have ht := congrArg (d i) he
  rw [d_one,d_mul] at ht
  rw [show d i g = -(d i f*g*g) by linear_combination g*ht - d i g*he]
  exact A.neg_mem (A.mul_mem (A.mul_mem hd hg) hg)

end Realize

end Heat.Helmholtz.Rational
