module

public import Heat.Helmholtz.InputsRealize

@[expose] public section

/-! Polynomial tests on axial jets have analytic representatives. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Parametric
open Null (germs)
open Line (evaluate)
open Realize (ringAt Compatible Send Transfer)
open Ray (Univariate)
open Heat.Helmholtz.Rational.Cauchy (First)
variable {Ω : Type} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

open MvPolynomial (pderiv)
open Fibre (pointAt sample)
open Ray (data data_succ keep_known)
variable {b : Fin n → K} {s : I → Batch p} {t : J → Batch p} {f : Batch p}

variable {Ω' Ω'' : Type} {ρ : Ω' → Ω}

open Fibre (Shows)

def Fits (a : K → Batch p) (A : K → Scalar) (x : Ω) :=
  ∀ j, Shows (A j) (a j x)

def readings (A : K → Scalar) (l : Fin 3) (j : K × ℕ) :=
  (Helmholtz.D (axis l))^[j.2] (A j.1)

lemma Fits.data {A : K → Scalar} (h : Fits a A x) (l : Fin 3) (j : K × ℕ) :
    Shows (readings A l j) (Ray.data l a j x) := by
  rcases j with ⟨j,k⟩
  induction k with
  | zero => exact h j
  | succ k ih =>
    rw [data_succ]
    simp only [readings,Function.iterate_succ_apply']
    exact ih.step l

lemma Fits.test {A : K → Scalar} (h : Fits a A x) (l : Fin 3) (q : Poly (K × ℕ)) :
    Shows (applyAt (readings A l) q) (pointAt p x (applyAt (Ray.data l a) q)) := by
  rw [map_applyAt]
  exact Shows.polynomial (h.data l) _

end Parametric

end Heat.Helmholtz.Rational
