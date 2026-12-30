module

public import Heat.Helmholtz.SingularSection

@[expose] public section

/-! Closure under the basic vector and Hessian operations in the symbol tests. -/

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

variable {P : Point → Prop} {A B : Stalk P} {U V : Bundle P}

lemma Compatible.sub (hu : Compatible U) (hv : Compatible V) :
    Compatible (P:=P) fun x h => U x h-V x h := fun i => (hu i).sub (hv i)

lemma Compatible.smul (hu : Compatible U) (ha : Coherent A) :
    Compatible (P:=P) fun x h => A x h • U x h := fun i => ha.mul (hu i)

lemma Compatible.dot (hu : Compatible U) (hv : Compatible V) :
    Coherent (P:=P) fun x h => U x h ⬝ᵥ V x h := by
  simp only [dotProduct,Fin.sum_univ_three]
  exact (((hu 0).mul (hv 0)).add ((hu 1).mul (hv 1))).add ((hu 2).mul (hv 2))

lemma Compatible.cross (hu : Compatible U) (hv : Compatible V) :
    Compatible (P:=P) fun x h => U x h ⨯₃ V x h := by
  intro i
  have hi (k l : Fin 3) := ((hu k).mul (hv l)).sub ((hu l).mul (hv k))
  fin_cases i
  · exact hi 1 2
  · exact hi 2 0
  exact hi 0 1

lemma Compatible.walk (hu : Compatible U) (ha : Coherent A) :
    Coherent (P:=P) fun x h => Umbilic.walk (U x h) (A x h) := hu.dot ha.grad

lemma Compatible.transport (hu : Compatible U) (hv : Compatible V) :
    Compatible (P:=P) fun x h => D (U x h) (V x h) :=
  fun i => hu.walk (hv i)

lemma Coherent.hess (ha : Coherent A) (hu : Compatible U) (hv : Compatible V) :
    Coherent (P:=P) fun x h => H (A x h) (U x h) (V x h) :=
  (hu.transport ha.grad).dot hv

end Heat.Helmholtz.Singular
