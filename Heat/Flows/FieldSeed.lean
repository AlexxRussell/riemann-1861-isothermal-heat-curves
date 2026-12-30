module

public import Heat.Flows.FieldShift

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}


open Frobenius FiniteHeat
variable {d : P} {l : Form} {u w : Vec} {N : Space} {T S : PolyMatrix} {J K : Segment}


def slot (i : Fin 4) : Vec := Pi.single i 1

lemma split_vec (x : Vec) : x = ∑ i, x i • slot i := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · change _ = x j * (Pi.single j (1 : P) : Vec) j
    rw [Pi.single_eq_same,mul_one]
  · intro i _ hi
    change x i * (Pi.single i (1 : P) : Vec) j = 0
    rw [Pi.single_eq_of_ne hi.symm,mul_zero]
  simp

def seed (l : Form) (d : P) : Data (Coeff d.natDegree) :=
  fun i => moments l d.natDegree (slot i)

lemma seed_point (hd : d ≠ 0) (h : Killed N d l) (r : PolyRow) (p : Labels) :
    observe (Cyclic.companion (signs d)) r p (seed l d) =
      moments l d.natDegree (point r p) := by
  rw [observe_apply,split_vec (point r p),map_sum]
  exact Finset.sum_congr rfl fun i _ =>
    (intertwine (f := moments l d.natDegree) (shift hd h) (r i p) (slot i)).symm

lemma seed_admissible (hd : d ≠ 0) (h : Killed (spanAt (rowField T S) p) d l) :
    Satisfies (readings (Cyclic.companion (signs d)) T S) p (seed l d) := by
  intro i
  unfold readings
  rw [seed_point hd h]
  funext j
  apply h.rows
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self i))

end Field
end Spectral
end Heat.Flows
