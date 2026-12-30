module

public import Heat.Helmholtz.RayQuasi

@[expose] public section

/-! Adjoining one axial derivative and reciprocal denominators turns the rational rule into a finite polynomial quasilinear system. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Heat.Helmholtz.Rational.Cauchy (First Law Along Admissible axial)
open Realize (Invariant gen Transfer Send)
variable {l : Fin 3} {K : Type} {a : K → Batch p} {c : Bool → Batch p}


structure Rule (K : Type) where
  den : Fin 3 → Plane K → Poly (Slab K)
  num : Fin 3 → Plane K → Poly (Slab K)

def Records (L : Rule K) (a : K → Batch p) (c : Bool → Batch p) (l : Fin 3) :=
  ∀ i j, Good (readAt p) (applyAt (prolong a c l) (L.den i j)) ∧
    applyAt (prolong a c l) (L.den i j) * d i (couple a c j) =
      applyAt (prolong a c l) (L.num i j)

lemma Systematic.records (h : Systematic a c l) : ∃ L, Records L a c l := by
  have ht (i j) : Known (readAt p) (prolong a c l) (d i (couple a c j)) := by
    rcases j with j|b
    · exact keep_known (fun j => Known.coord (s:=prolong a c l) (.inl j))
        ((h.state j).lower i).base
    exact ((h.control b).lower i).base
  unfold Known at ht
  choose den num hd hn using ht
  exact ⟨⟨den,num⟩,fun i j => ⟨hd i j,hn i j⟩⟩

abbrev Aux (K : Type) := Slab K ⊕ (Fin 3 × Plane K)

def auxiliary (L : Rule K) (a : K → Batch p) (c : Bool → Batch p) (l : Fin 3) :
    Aux K → Batch p :=
  Sum.elim (prolong a c l) (fun j => Ring.inverse (applyAt (prolong a c l) (L.den j.1 j.2)))

variable {L : Rule K}

lemma Records.inv (h : Records L a c l) (i j) :
    applyAt (prolong a c l) (L.den i j) * auxiliary L a c l (.inr (i,j)) = 1 :=
  Ring.mul_inverse_cancel _ (Realize.unit_of_good (h i j).1)

theorem Records.quasi (h : Records L a c l) : Quasi l (auxiliary L a c l) := by
  let z := auxiliary L a c l
  let A := Realize.algebra z
  have hu (j) : prolong a c l j ∈ A := Realize.coord z (.inl j)
  have hd (i j) : d i (couple a c j) ∈ A := by
    have he : d i (couple a c j) = z (.inr (i,j)) * applyAt (prolong a c l) (L.num i j) := by
      rw [←(h i j).2,←mul_assoc,mul_comm _ (applyAt _ _),h.inv,one_mul]
    rw [he]
    exact A.mul_mem (Realize.coord _ _) (Realize.polynomial_mem _ hu _)
  have ht (i j) : First z (d l ∘ z) (d i (prolong a c l j)) := by
    rcases j with j|b
    · exact .of_mem (hd i j)
    change First z (d l ∘ z) (d i (d l (c b)))
    rw [d_comm]
    exact line_first l (hd i (.inr b))
  rintro i (j|⟨k,j⟩)
  · exact ht i j
  exact inverse_first (h.inv k j) (Realize.coord z _) (derivative_first hu (ht i) _)

end Ray

end Heat.Helmholtz.Rational
