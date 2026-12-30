module

public import Heat.Helmholtz.WideWaveDimension
public import Heat.Helmholtz.WideWaveDirections

@[expose] public section

/-! A leading germ and its first reduced Laplacian retain enough trace cancellation for conic multiplication. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Null (diff)
open Conic (coord coord_degree)
variable {F G a b : germs p} {V W : Fin 3 → germs p}

def Low (n : ℕ) (F : germs p) := ∀ k < n, F ∈ vanish p k

lemma low (h : Conic.Sound n F) : Low n F := fun _ hk => (h _ hk).1

lemma low_add (h : Conic.Sound n F) (k : Conic.Sound n G) : Conic.Sound n (F+G) :=
  fun i hi => ⟨(vanish p i).add_mem (h _ hi).1 (k _ hi).1,
    (h _ hi).2.add (k _ hi).2⟩

lemma low_mul (a : germs p) (h : Conic.Sound n F) : Conic.Sound n (a*F) := by
  intro i hi
  refine ⟨(vanish p i).mul_mem_left _ (h _ hi).1,?_⟩
  intro k hk
  rw [Recovery.lap_mul]
  refine (vanish p k).add_mem ((vanish p k).add_mem
    ((vanish p k).mul_mem_left _ ((h _ hi).2 _ hk))
    ((vanish p k).mul_mem_left _ (h k (by omega)).1))
    ((vanish p k).mul_mem_left _ ((vanish p k).sum_mem fun j _ => ?_))
  exact (vanish p k).mul_mem_left _ (Line.lower (h (k+1) (by omega)).1 _)

structure Layer (n : ℕ) (F : germs p) : Prop where
  now : Conic.Sound (n+1) F
  next : Conic.Sound n (Line.lap F)

lemma Layer.add (h : Layer n F) (k : Layer n G) : Layer n (F+G) := by
  exact ⟨low_add h.now k.now, by rw [Line.lap_add]; exact low_add h.next k.next⟩

lemma Layer.deriv (h : Layer (n+1) F) (i : Fin 3) : Layer n (Line.grad F i) := by
  exact ⟨h.now.next _, by rw [Line.grad,Line.lap_diff]; exact h.next.next _⟩

lemma Layer.mul (h : Layer n F) (a : germs p) : Layer n (a*F) := by
  refine ⟨low_mul _ h.now,?_⟩
  rw [Recovery.lap_mul,two_mul,dotProduct,Fin.sum_univ_three]
  have h1 := low_mul a h.next
  have h2 := low_mul (Line.lap a) (show Conic.Sound n F from fun i hi => h.now i (by omega))
  have h₃ (i : Fin 3) : Conic.Sound n (Line.grad a i * Line.grad F i) := low_mul _ (h.now.next _)
  have h4 := low_add (low_add (h₃ 0) (h₃ 1)) (h₃ 2)
  exact low_add (low_add h1 h2) (low_add h4 h4)

end WideWave

end Heat.Helmholtz.Rational
