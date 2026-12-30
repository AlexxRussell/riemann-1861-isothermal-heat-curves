module

public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Heat.Gram
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Energy
open scoped RealInnerProductSpace
open InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

variable (L : ℕ → H →L[ℝ] ℝ) {m n : ℕ} {x y : H}

def pairing : H →L[ℝ] H →L[ℝ] ℝ := innerSL ℝ (E := H)

omit [CompleteSpace H] in
lemma pairing_apply (x y : H) : pairing x y = ⟪x,y⟫ := rfl

/-- The energy of the first n rows includes the ambient Hilbert norm. -/
def form (n : ℕ) : H →L[ℝ] H →L[ℝ] ℝ :=
  pairing + ∑ i ∈ Finset.range n, (L i).smulRight (L i)

def cost (n : ℕ) (x : H) := ‖x‖^2 + ∑ i ∈ Finset.range n, (L i x)^2

omit [CompleteSpace H] in
lemma form_apply (n : ℕ) (x y : H) :
    form L n x y = ⟪x,y⟫ + ∑ i ∈ Finset.range n, L i x * L i y := by
  simp [form,pairing_apply]

omit [CompleteSpace H] in
lemma diagonal (n : ℕ) (x : H) : form L n x x = cost L n x := by
  rw [form_apply,real_inner_self_eq_norm_sq]
  simp [cost,sq]

omit [CompleteSpace H] in
lemma symmetric (n : ℕ) (x y : H) : form L n x y = form L n y x := by
  rw [form_apply,form_apply,real_inner_comm]
  exact congrArg (_+·) (Finset.sum_congr rfl fun _ _ => mul_comm _ _)

omit [CompleteSpace H] in
lemma lower (n : ℕ) (x : H) : ‖x‖^2 ≤ cost L n x := by
  unfold cost
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)

omit [CompleteSpace H] in
lemma cost_mono (h : m ≤ n) (x : H) : cost L m x ≤ cost L n x := by
  unfold cost
  exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono h) (fun _ _ _ => sq_nonneg _)) _

omit [CompleteSpace H] in
theorem coercive (n : ℕ) : IsCoercive (form L n) :=
  ⟨1,one_pos,fun x => by rw [one_mul,←sq,diagonal]; exact lower L n x⟩

/-- The forward operator is I plus the sum of the first n rank-one
outer products. Its inverse is defined on the entire Hilbert space. -/
def normal (n : ℕ) : H ≃L[ℝ] H := (coercive L n).continuousLinearEquivOfBilin

def resolvent (n : ℕ) : H →L[ℝ] H := (normal L n).symm.toContinuousLinearMap

lemma normal_apply (n : ℕ) (x y : H) : ⟪normal L n x,y⟫ = form L n x y :=
  (coercive L n).continuousLinearEquivOfBilin_apply x y

lemma inverse (n : ℕ) (x : H) : normal L n (resolvent L n x) = x := (normal L n).apply_symm_apply _
lemma inverse' (n : ℕ) (x : H) : resolvent L n (normal L n x) = x := (normal L n).symm_apply_apply _

lemma solve (n : ℕ) (x y : H) : form L n (resolvent L n x) y = ⟪x,y⟫ := by
  rw [←normal_apply,inverse]

lemma energy (n : ℕ) (x : H) : cost L n (resolvent L n x) = ⟪x,resolvent L n x⟫ := by
  rw [←diagonal,solve]

lemma self_adj (n : ℕ) (x y : H) : ⟪resolvent L n x,y⟫ = ⟪x,resolvent L n y⟫ := by
  rw [real_inner_comm,←solve L n y,←solve L n x,symmetric]

end Energy
end Heat.Flows
