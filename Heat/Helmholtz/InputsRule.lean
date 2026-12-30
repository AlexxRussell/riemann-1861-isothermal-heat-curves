module

public import Heat.Helmholtz.FibreAll

@[expose] public section

/-! Finite rational systems driven by a list of designated axial derivatives. -/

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
variable {Ω : Type*} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

abbrev Base (K : Type) (n : ℕ) := K ⊕ Fin n
abbrev Aux (K : Type) (n : ℕ) := Base K n ⊕ (Fin 3 × K)

structure Rule (K : Type) (n : ℕ) where
  num : Fin 3 → K → Poly (Base K n)
  den : Fin 3 → K → Poly (Base K n)

def inputs (a : K → Batch p) (l : Fin 3) (b : Fin n → K) := d l ∘ a ∘ b

def joined (a : K → Batch p) (l : Fin 3) (b : Fin n → K) : Base K n → Batch p :=
  Sum.elim a (inputs a l b)

def auxiliary (L : Rule K n) (a : K → Batch p) (l : Fin 3) (b : Fin n → K) :
    Aux K n → Batch p :=
  Sum.elim (joined a l b) fun j =>
    Ring.inverse (applyAt (joined a l b) (L.den j.1 j.2))

def Determined (a : K → Batch p) (l : Fin 3) (b : Fin n → K) :=
  ∀ i j, Known (readAt p) (joined a l b) (d i (a j))

def Records (L : Rule K n) (a : K → Batch p) (l : Fin 3) (b : Fin n → K) :=
  ∀ i j, Good (readAt p) (applyAt (joined a l b) (L.den i j)) ∧
    applyAt (joined a l b) (L.den i j) * d i (a j) =
      applyAt (joined a l b) (L.num i j)

variable {L : Rule K n} {b : Fin n → K}

lemma Determined.records (h : Determined a l b) : ∃ L, Records L a l b := by
  unfold Determined Known at h
  choose den num hd hn using h
  exact ⟨⟨num,den⟩,fun i j => ⟨hd i j,hn i j⟩⟩

lemma Records.inv (h : Records L a l b) (i j) :
    applyAt (joined a l b) (L.den i j) * auxiliary L a l b (.inr (i,j)) = 1 :=
  Ring.mul_inverse_cancel _ (Realize.unit_of_good (h i j).1)

lemma Records.rate (h : Records L a l b) (i j) :
    d i (a j) = auxiliary L a l b (.inr (i,j)) * applyAt (joined a l b) (L.num i j) := by
  rw [←(h i j).2,←mul_assoc,mul_comm _ (applyAt _ _),h.inv,one_mul]

theorem Records.quasi (h : Records L a l b) : Ray.Quasi l (auxiliary L a l b) := by
  let z := auxiliary L a l b
  let A := Realize.algebra z
  have hu (j) : joined a l b j ∈ A := Realize.coord z (.inl j)
  have hd (i j) : d i (a j) ∈ A := by
    rw [h.rate]
    exact A.mul_mem (Realize.coord _ _) (Realize.polynomial_mem _ hu _)
  have ht (i j) : First z (d l ∘ z) (d i (joined a l b j)) := by
    rcases j with j|j
    · exact .of_mem (hd i j)
    change First z (d l ∘ z) (d i (d l (a (b j))))
    rw [d_comm]
    exact Ray.line_first l (hd i (b j))
  rintro i (j|⟨k,j⟩)
  · exact ht i j
  exact Ray.inverse_first (h.inv k j) (Realize.coord z _) (Ray.derivative_first hu (ht i) _)

end Parametric

end Heat.Helmholtz.Rational
