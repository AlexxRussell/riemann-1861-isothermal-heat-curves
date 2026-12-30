module

public import Heat.Helmholtz.RayFirstOps

@[expose] public section

/-! Quasilinear equations on a finite tuple of analytic germ families. -/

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


def Quasi (l : Fin 3) (a : K → Batch p) :=
  ∀ i j, First a (d l ∘ a) (d i (a j))

lemma derivative_first {r : K → Batch p} {i : Fin 3} {z : I → Batch p}
    (h : ∀ j, z j ∈ Realize.algebra a)
    (hd : ∀ j, First a r (d i (z j))) (q : Poly I) :
    First a r (d i (applyAt z q)) := by
  induction q using MvPolynomial.induction_on with
  | C n =>
    rw [applyAt_C,Realize.d_integer]
    exact .of_mem (Realize.algebra a).zero_mem
  | add f g hf hg =>
    rw [map_add,d_add]
    exact hf.add hg
  | mul_X f j hf =>
    rw [map_mul,applyAt_X,d_mul]
    exact (hf.right (h j)).add ((hd j).left (Realize.polynomial_mem _ h f))

lemma line_first (l : Fin 3) (hf : f ∈ Realize.algebra a) : First a (d l ∘ a) (d l f) := by
  obtain ⟨q,rfl⟩ := hf
  exact derivative_first (Realize.coord a) (fun j => First.axial j) q

lemma inverse_first {r : K → Batch p} {i : Fin 3}
    (he : f*g = 1) (hg : g ∈ Realize.algebra a) (hd : First a r (d i f)) :
    First a r (d i g) := by
  have ht := congrArg (d i) he
  rw [d_one,d_mul] at ht
  rw [show d i g = -(d i f*g*g) by linear_combination g*ht - d i g*he]
  exact ((hd.right hg).right hg).neg

end Ray

end Heat.Helmholtz.Rational
