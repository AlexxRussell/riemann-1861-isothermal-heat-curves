module

public import Heat.Helmholtz.RecoveryVertical

@[expose] public section

/-! Trace decomposition in the gradient frame with denominators cleared. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

variable {p : Point} {I : Ideal (germs p)} {a b c d f g h u v t : germs p}
  {A B V : Vec p} {m n k : ℕ}


abbrev axisG (p : Point) (i : Fin 3) : Vec p := Pi.single i 1

lemma metric_formula {R : Type*} [CommRing R] (A B X Y : Fin 3 → R) :
    let T := A ⨯₃ B
    (T ⬝ᵥ T) * (X ⬝ᵥ Y) = (T ⬝ᵥ X) * (T ⬝ᵥ Y) +
      (B ⬝ᵥ B)*(A ⬝ᵥ X)*(A ⬝ᵥ Y) - (A ⬝ᵥ B)*((A ⬝ᵥ X)*(B ⬝ᵥ Y)+(B ⬝ᵥ X)*(A ⬝ᵥ Y)) +
      (A ⬝ᵥ A)*(B ⬝ᵥ X)*(B ⬝ᵥ Y) := by
  intro T
  have hh := cross_dot_cross T X T Y
  rw [show T ⨯₃ X = _ from cross_cross_eq_smul_sub_smul A B X,
    show T ⨯₃ Y = _ from cross_cross_eq_smul_sub_smul A B Y,
    dotProduct_comm X T] at hh
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm B A] at hh
  linear_combination -hh

lemma H_sum (f : germs p) (A B : Vec p) :
    H f A B = ∑ i, (A ⬝ᵥ Line.grad (Line.grad f i))*B i := rfl

lemma axis_dot (X : Vec p) (i : Fin 3) : X ⬝ᵥ axisG p i = X i := by
  exact dotProduct_single_one X i

lemma metric_trace (f : germs p) (A B : Vec p) :
    let T := A ⨯₃ B
    (B ⬝ᵥ B)*H f A A - 2*(A ⬝ᵥ B)*H f A B + (A ⬝ᵥ A)*H f B B =
      (T ⬝ᵥ T)*Line.lap f - H f T T := by
  intro T
  have hh (i : Fin 3) := metric_formula A B (Line.grad (Line.grad f i)) (axisG p i)
  have ht := congrArg (fun (u : Fin 3 → germs p) => ∑ i, u i) (funext hh)
  simp only [axis_dot,Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_assoc,
    ←Finset.mul_sum] at ht
  have h₀ : Line.lap f = ∑ i, Line.grad (Line.grad f i) i := by rw [Fin.sum_univ_three]; rfl
  rw [h₀]
  have hm := H_symm f B A
  simp only [H_sum] at hm ⊢
  unfold T
  linear_combination -ht + (A ⬝ᵥ B)*hm

end Heat.Helmholtz.Recovery
