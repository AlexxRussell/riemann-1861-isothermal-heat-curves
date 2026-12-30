module

public import Heat.Helmholtz.RayChain

@[expose] public section

/-! The tangent-vector correction for an invertible graph is the Hessian applied to tangential perturbations. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Null (diff diff_add diff_mul)
open scoped Line
open Line (smul_diff diff_sum)
open Wave (delta delta_diff delta_zero)

variable {A B : Fin 3 → Batch p} {U V : Fin 3 → germs (p x)}


def changeAxis {o : Point} (G H : Fin 3 → germs o) :=
  Line.grad (H 0) ⨯₃ Line.grad (G 1) + Line.grad (G 0) ⨯₃ Line.grad (H 1)

def transport {o : Point} (G H : Fin 3 → germs o) (b c : germs o) :=
  b * Invertible.fibre (Conic.tangent G) (H 0) + c * Invertible.fibre (Conic.tangent G) (H 1)

lemma sweep {o : Point} {G : Fin 3 → germs o} (H : Fin 3 → germs o)
    {F b c : germs o} (h : Line.grad F = b • Line.grad (G 0) + c • Line.grad (G 1)) :
    Invertible.fibre (Conic.tangent G) F = 0 ∧
    transport G H b c + Invertible.fibre (changeAxis G H) F = 0 := by
  simp only [transport,changeAxis,Invertible.fibre,Conic.tangent,h,dotProduct,
    Fin.sum_univ_three,cross_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Matrix.cons_val]
  constructor <;> ring

lemma start_chain (h : Steady s u x v n f) {b c : Batch p}
    (hk : ∀ y, Line.grad (f y) =
      b y • Line.grad (A 0 y) + c y • Line.grad (A 1 y)) (H : Fin 3 → germs (p x)) :
    VerticalChain s u x v (vector (A 0) ⨯₃ vector (A 1)) (changeAxis (readVec A x) H)
      n f (transport (readVec A x) H (b x) (c x)) := by
  have hs (y) (V : Fin 3 → germs (p y)) := sweep (G:=readVec A y) V (hk y)
  have hw : walk (vector (A 0) ⨯₃ vector (A 1)) f = 0 := by
    funext y
    change walk _ _ y = 0
    simp only [walk,dotProduct,Finset.sum_apply,Pi.mul_apply]
    change readVec (vector (A 0) ⨯₃ vector (A 1)) y ⬝ᵥ Line.grad (f y) = 0
    rw [read_cross]
    exact (hs y 0).1
  refine ⟨h,?_⟩
  rw [hw,(hs x H).2]
  exact Sense.zero

end Ray

end Heat.Helmholtz.Rational
