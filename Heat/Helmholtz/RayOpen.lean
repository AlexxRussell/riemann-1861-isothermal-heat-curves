module

public import Heat.Helmholtz.RayDictionary

@[expose] public section

/-! Detect distinct eigenvalues, three independent gradient pairs, and nonzero second Gram minor by one polynomial guard. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Realize (Domain Solution Preserves Starts Graph Send Transfer Augment extend)
variable {K : Type} {L : SystemN K} {z : K → Batch p}
  {o : Point} {y : K → ℝ} {t : K → germs o}

variable {D : Source p} {φ : Transfer s o}
  {U : Fin 3 → germs o} {a b c : germs o} {T : Coordinate n → germs o}

def area (a b : germs o) := Singular.direction a b ⬝ᵥ Singular.direction a b

def minor (a b : germs o) := Singular.alongGram a b ⨯₃ Singular.secondGram a b

def detector (r U : Fin 3 → germs o) :=
  (r 0-r 1)*(r 0-r 2)*(r 1-r 2) * area (U 0) (U 1) *
    area (U 1) (U 2) * area (U 2) (U 0) *
    (minor (U 0) (U 1) ⬝ᵥ minor (U 0) (U 1))

def gate (n : ℕ) : Test (Coordinate n) :=
  fun _ T => detector (rates T) (modes T)

def gateAt (D : Source p) (x : Ω) :=
  detector (fun i => Null.const (p x) (D.rates i x)) (readVec D.modes x)

lemma send_cross {R S : ∀ x, Fin 3 → germs (p x)} {U V : Fin 3 → germs o}
    (h : ∀ i, Send φ (fun x => R x i) (U i))
    (k : ∀ i, Send φ (fun x => S x i) (V i)) :
    ∀ i, Send φ (fun x => (R x ⨯₃ S x) i) ((U ⨯₃ V) i) := by
  intro i
  fin_cases i
  · exact ((h 1).mul (k 2)).sub ((h 2).mul (k 1))
  · exact ((h 2).mul (k 0)).sub ((h 0).mul (k 2))
  exact ((h 0).mul (k 1)).sub ((h 1).mul (k 0))

lemma send_dot {R S : ∀ x, Fin 3 → germs (p x)} {U V : Fin 3 → germs o}
    (h : ∀ i, Send φ (fun x => R x i) (U i))
    (k : ∀ i, Send φ (fun x => S x i) (V i)) :
    Send φ (fun x => R x ⬝ᵥ S x) (U ⬝ᵥ V) := by
  simp only [dotProduct,Fin.sum_univ_three]
  exact (((h 0).mul (k 0)).add ((h 1).mul (k 1))).add ((h 2).mul (k 2))

lemma send_dir (h : Send φ f a) (k : Send φ g b) :
    ∀ i, Send φ (fun x => Singular.direction (f x) (g x) i) (Singular.direction a b i) :=
  send_cross (R:=fun x => Line.grad (f x)) (S:=fun x => Line.grad (g x))
    (U:=Line.grad a) (V:=Line.grad b) h.grad k.grad

lemma send_area (h : Send φ f a) (k : Send φ g b) :
    Send φ (fun x => area (f x) (g x)) (area a b) := send_dot (send_dir h k) (send_dir h k)

end Ray

end Heat.Helmholtz.Rational
