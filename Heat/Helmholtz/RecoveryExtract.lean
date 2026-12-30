module

public import Heat.Helmholtz.RecoveryRows

@[expose] public section

/-! Invert the pullback of each covector, including in the quotient by any spatial order of the vertical ideal. -/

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

variable {F G K L : Rows p}


def Regular (a b : germs p) := IsUnit ((Line.grad a ⨯₃ Line.grad b) ⬝ᵥ (Line.grad a ⨯₃ Line.grad b))

lemma Regular.separate (h : Regular a b)
    (he : ∀ i, c*Line.grad a i + d*Line.grad b i ∈ I) : c ∈ I ∧ d ∈ I := by
  have h₀ (X : Vec p) : (c • Line.grad a + d • Line.grad b) ⬝ᵥ X ∈ I := by
    rw [dotProduct_comm]
    exact dot_mem X he
  have h₁ := zero_of_mem (h₀ (Line.grad a))
  have h₂ := zero_of_mem (h₀ (Line.grad b))
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,dotProduct_comm (Line.grad b)
    (Line.grad a),map_add,map_mul] at h₁ h₂
  constructor <;> apply cancel h <;> apply mem_of_zero <;>
    rw [cross_dot_cross,dotProduct_comm (Line.grad b) (Line.grad a)] <;>
    simp only [map_sub,map_mul]
  · linear_combination modI I (Line.grad b ⬝ᵥ Line.grad b) * h₁ -
      modI I (Line.grad a ⬝ᵥ Line.grad b)*h₂
  linear_combination modI I (Line.grad a ⬝ᵥ Line.grad a) * h₂ -
      modI I (Line.grad a ⬝ᵥ Line.grad b)*h₁

lemma Chain.derivatives (h : Chain I n a b F) (hr : Regular a b)
    {i j : ℕ} (hk : i+j+k+1 ≤ n) (hf : F i j ∈ jet I (k+1)) :
    F (i+1) j ∈ jet I k ∧ F i (j+1) ∈ jet I k := by
  apply hr.separate
  intro l
  simpa only [sub_sub_cancel] using (jet I k).sub_mem (lower_grad hf l) (h i j k hk l)

lemma Chain.extract (h : Chain I n a b F) (hr : Regular a b) (hf : F 0 0 ∈ jet I n) :
    Depth I n F := by
  intro i j k hk
  induction i generalizing j k with
  | zero =>
    induction j generalizing k with
    | zero => exact small hf (by omega)
    | succ j ih => exact (h.derivatives hr (i := 0) (j := j) (k := k)
        (by omega) (ih (k+1) (by omega))).2
  | succ i ih => exact (h.derivatives hr (i := i) (j := j) (k := k)
      (by omega) (ih j (k+1) (by omega))).1

lemma Depth.coeff (h : Depth I n F) : Coeff I n F := fun i j hij => h i j 0 hij

lemma Depth.value (h : Depth I n F) : F 0 0 ∈ jet I n := h 0 0 _ (by omega)

lemma Chain.le (h : Chain I n a b F) (hk : k ≤ n) : Chain I k a b F :=
  fun _ _ _ hh => h _ _ _ (hh.trans hk)

lemma Coeff.le (h : Coeff I n F) (hk : k ≤ n) : Coeff I k F :=
  fun _ _ hh => h _ _ (hh.trans hk)

end Heat.Helmholtz.Recovery
