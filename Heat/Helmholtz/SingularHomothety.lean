module

public import Heat.Helmholtz.SingularParallel

@[expose] public section

/-! Differentiation along a translation or homothety commutes with the Laplacian up to its scaling weight. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
local notation "D" => Umbilic.transport
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

variable {p : Point} {I : Ideal (germs p)} {X Y : Model p} {M : Law}
  {N A B U V W : Vec p} {a b c d f g t u v w : germs p}
  {n : ℕ} {i : Fin 3} {r s : ℝ} {R S : Cube}
  {ρ τ m l h z : germs p} {q : Point} {κ : ℝ}

open Null (const)
open Recovery (axisG)

lemma walk_axis (f : germs p) (i : Fin 3) :
    walk (axisG p i) f = Line.grad f i := by
  rw [walk,axisG,single_one_dotProduct]

lemma transport_axis (U : Vec p) (i : Fin 3) :
    D U (axisG p i) = 0 := by
  funext j
  by_cases h : j = i
  · subst j
    rw [Umbilic.transport,axisG,Pi.single_eq_same,walk_one]
    rfl
  rw [Umbilic.transport,axisG,Pi.single_eq_of_ne h,walk_zero]
  rfl

lemma Axis.hessian (ha : Axis m κ) (i j : Fin 3) :
    Line.grad (Line.grad m j) i = const p κ * axisG p i j := by
  rw [←walk_axis]
  exact congrFun (ha.derivative (axisG p i)) j

lemma Axis.lap (ha : Axis m κ) : Line.lap m = const p (3*κ) := by
  rw [Recovery.trace_sum,Fin.sum_univ_three]
  simp only [ha.hessian,axisG,Pi.single_eq_same,mul_one,map_mul,map_ofNat]
  ring

lemma Axis.speed_diff (ha : Axis m κ) (U : Vec p) :
    walk U (speed m) = 2*const p κ*walk U m := by
  rw [Umbilic.speed_diff,H,ha.derivative,smul_dotProduct,smul_eq_mul,mul_assoc]
  rfl

lemma Axis.speed_along (ha : Axis m κ) : Along m (speed m) := by
  refine ⟨2 * const p κ,grad_from_walk ?_⟩
  intro U
  rw [ha.speed_diff,dotProduct_smul,smul_eq_mul]
  rfl

lemma Axis.commute (ha : Axis m κ) (f : germs p) (i : Fin 3) :
    Line.grad (walk (Line.grad m) f) i =
      walk (Line.grad m) (Line.grad f i) + const p κ * Line.grad f i := by
  have he := Umbilic.walk_comm f (axisG p i) (Line.grad m)
  rw [ha.derivative,transport_axis,sub_zero,walk_axis,walk_axis] at he
  have hz : walk (const p κ • axisG p i) f = const p κ * Line.grad f i := by
    rw [← walk_axis,walk,walk,smul_dotProduct,smul_eq_mul]
  rw [hz] at he
  linear_combination he

lemma Axis.commute₂ (ha : Axis m κ) (f : germs p) (i : Fin 3) :
    Line.grad (Line.grad (walk (Line.grad m) f) i) i =
      walk (Line.grad m) (Line.grad (Line.grad f i) i) +
      2 * const p κ * Line.grad (Line.grad f i) i := by
  rw [ha.commute,grad_add,Pi.add_apply,ha.commute,grad_mul,Umbilic.grad_const,smul_zero,
    zero_add,Pi.smul_apply,smul_eq_mul]
  ring

lemma Axis.commutator (ha : Axis m κ) (f : germs p) :
    Line.lap (walk (Line.grad m) f) =
      walk (Line.grad m) (Line.lap f) + 2*const p κ*Line.lap f := by
  rw [Recovery.trace_sum,Recovery.trace_sum,Fin.sum_univ_three,Fin.sum_univ_three]
  simp only [ha.commute₂,walk_add]
  ring

lemma Axis.invariant (ha : Axis m κ) (hh : walk (Line.grad m) h = 0) :
    walk (Line.grad m) (speed m * Line.lap h) = 0 := by
  have he := ha.commutator h
  rw [hh,show Line.lap (0 : germs p) = 0 by simp [Line.lap]] at he
  rw [walk_mul,ha.speed_diff]
  change 2 * const p κ * speed m * Line.lap h + _ = 0
  linear_combination -speed m * he

end Heat.Helmholtz.Singular
