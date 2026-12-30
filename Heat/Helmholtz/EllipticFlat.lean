module

public import Heat.Helmholtz.EllipticAlong

@[expose] public section

/-! Flatness and a rank-one identity on the orthogonal complement of a complex null vector. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

lemma along_along (A B : V p) (f : Q p) :
    along A (along B f) = along (move A B) f + hess f A B := by
  rw [show along B f = B ⬝ᵥ G f from rfl,along_dot,dotProduct_comm B]
  rfl

lemma flat (A B C : V p) :
    move A (move B C) - move B (move A C) = move (move A B - move B A) C := by
  funext i
  change along A (along B (C i)) - along B (along A (C i)) =
    along (move A B - move B A) (C i)
  rw [along_along,along_along,hess_symm (C i) A,add_sub_add_right_eq_sub,
    along,along,along,sub_dotProduct]

lemma null_formula (hL : L ⬝ᵥ L = 0) (hA : L ⬝ᵥ A = 0) (hC : L ⬝ᵥ C = 0) (B : V p) :
    -(L ⬝ᵥ B)^2*(A ⬝ᵥ C) = ((L ⨯₃ B) ⬝ᵥ A)*((L ⨯₃ B) ⬝ᵥ C) := by
  have hh := Recovery.metric_formula L B A C
  dsimp only at hh
  rw [cross_dot_cross,dotProduct_comm B L,hL,hA,hC] at hh
  linear_combination hh

lemma null_rank (hL : L ⬝ᵥ L = 0) (hB : IsUnit (L ⬝ᵥ B))
    (hN : L ⬝ᵥ N = 0) (hA : L ⬝ᵥ A = 0) (hC : L ⬝ᵥ C = 0) :
    (N ⬝ᵥ N)*(A ⬝ᵥ C) = (A ⬝ᵥ N)*(C ⬝ᵥ N) := by
  apply ((hB.pow 2).neg.pow 2).mul_left_cancel
  rw [show ∀ a b d : Q p, a^2*(b*d) = (a*b)*(a*d) from fun _ _ _ => by ring]
  rw [show ∀ a b d : Q p, a^2*(b*d) = (a*b)*(a*d) from fun _ _ _ => by ring]
  rw [null_formula hL hN hN,null_formula hL hA hC,null_formula hL hA hN,null_formula hL hC hN]
  ring

lemma vector_ext (h : ∀ A : V p, A ⬝ᵥ B = A ⬝ᵥ C) : B = C := by
  funext i
  simpa using h (Pi.single i 1)

lemma rank_normal (hL : L ⬝ᵥ L = 0) (hB : IsUnit (L ⬝ᵥ B)) (hN : L ⬝ᵥ N = 0)
    (hA : L ⬝ᵥ A = 0) (hC : L ⬝ᵥ C = 0) (hu : IsUnit (N ⬝ᵥ N))
    (he : A ⬝ᵥ N = f*(N ⬝ᵥ N)) : A ⬝ᵥ C = f * (C ⬝ᵥ N) := by
  apply hu.mul_left_cancel
  rw [null_rank hL hB hN hA hC,he]
  ring

end Heat.Helmholtz.Elliptic
