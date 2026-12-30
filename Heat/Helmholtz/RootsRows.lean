module

public import Heat.Helmholtz.RootsData

@[expose] public section

/-! Resolving both differential rows into contractions in the original frame. -/

noncomputable section
namespace Heat.Helmholtz.Roots
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Recovery (Harmonic)
open Singular (Vec3 Mat3 Ten3 part trans rad size)

open Recovery (Cube)
open Singular (Form bil contract skew shear horiz)

variable {R S : Cube} {A B P Q : Point} {z w a b c : ℂ}

open Recovery (Model Law System Rows Kernel)
open Null (germs)
open Line (evaluate)
open Singular (seed derivative pivot seed_dot)
open Umbilic (H walk)

variable {p : Point} {X Y : Model p} {M : Law}

open Singular (seed_sub seed_smul seed_double outer linear_rows traced_rows derivative_smul
    derivative_neg derivative_double contract_add contract_sub contract_smul contract_neg)

lemma cross_term {F : Rows p} (hf : Recovery.Tracks X.a X.b F) (S : Cube) (i : Fin 3) :
    contract (outer (seed (Line.grad (F 0 0))) (axisB X)) S i =
      coeff F 1 0 * part S (axisA X) (axisB X) i +
      coeff F 0 1 * part S (axisB X) (axisB X) i := by
  rw [contract,Finset.sum_comm]
  simp only [part,Singular.bil_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [axisA,axisB,seed,outer,Pi.smul_apply,smul_eq_mul,hf 0 0,zero_add,map_add,map_mul,
    coeff]
  ring

lemma square_row (h : Kernel X R S) (i j : Fin 3) :
    axisA X ⬝ᵥ R i j - coeff X.U 0 0 * (axisB X ⬝ᵥ S i j) = 0 := by
  have hh := linear_rows h.square i j
  rw [seed_smul,map_neg,smul_dotProduct,smul_eq_mul,neg_mul,← sub_eq_add_neg] at hh
  exact hh

lemma mixed_row (h : Kernel X R S) (i j : Fin 3) :
    axisB X ⬝ᵥ R i j + (axisA X ⬝ᵥ S i j - 2 * pivot X * (axisB X ⬝ᵥ S i j)) = 0 := by
  have hh := linear_rows h.mixed i j
  rw [seed_double,sub_dotProduct,smul_dotProduct,smul_eq_mul] at hh
  exact hh

lemma square_trace (h : Kernel X R S) (hs : System M X) (i : Fin 3) :
    contract (formA X) R i - coeff X.U 0 0 * contract (formB X) S i =
      coeff X.U 1 0 * part S (axisA X) (axisB X) i +
      coeff X.U 0 1 * part S (axisB X) (axisB X) i := by
  have hh := traced_rows h.square i
  rw [neg_smul,derivative_neg,derivative_smul,contract_neg,contract_add,contract_smul,
    show seed (Line.grad X.b) = axisB X from rfl,cross_term hs.trackU] at hh
  unfold coeff formA formB at *
  linear_combination hh

lemma mixed_trace (h : Kernel X R S) (hs : System M X) (i : Fin 3) :
    contract (formB X) R i + (contract (formA X) S i - 2*pivot X*contract (formB X) S i) =
      2 * (coeff X.V 1 0 * part S (axisA X) (axisB X) i +
           coeff X.V 0 1 * part S (axisB X) (axisB X) i) := by
  have hh := traced_rows h.mixed i
  rw [derivative_double,contract_sub,contract_add,contract_smul,contract_smul,
    show seed (Line.grad X.b) = axisB X from rfl,cross_term hs.trackV] at hh
  unfold formA formB
  linear_combination hh

end Heat.Helmholtz.Roots
