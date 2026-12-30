module

public import Heat.Flows.ConnectionRegular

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


namespace Connection

open Matrix
variable {x y : RealRow} {r s : PolyRow} {n : ℕ} {a b : ℝ} {F G : Family}


def Main (r : PolyRow) (p : Labels) (n : ℕ) (x : RealRow) := Leading (point r p) n x

lemma Main.zero (p : Labels) (n : ℕ) : Main 0 p n 0 := fun _ => High.zero _ _

lemma Main.neg (h : Main r p n x) : Main (-r) p n (-x) := leading_neg h

lemma Main.add (h : Main r p n x) (k : Main s p n y) : Main (r+s) p n (x+y) :=
  fun j => (h j).add (k j)

lemma Main.sub (h : Main r p n x) (k : Main s p n y) : Main (r-s) p n (x-y) :=
  leading_sub h k

lemma Main.scale (h : Main r p n x) (hf : F p = Polynomial.C a) :
    Main (F • r) p n (a • x) := by
  intro i
  change High (F p * point r p i) (wt i) n (a * x i)
  rw [hf]
  simpa only [zero_add,add_zero] using (High.const a 0).mul (m := n) (h i)

lemma Main.raise (h : Main r p n x) {m : ℕ} (hm : n < m) : Main r p m 0 :=
  fun i => (h i).raise hm

lemma main_unit (i : Fin 4) (p : Labels) : Main (unitRow Family i) p (wt i) (axis i) := by
  intro j
  by_cases hj : j = i
  · subst j
    simp only [point,unitRow,Pi.single_eq_same,Pi.one_apply,axis]
    simpa only [map_one] using High.const 1 (wt i)
  simp only [point,unitRow,axis,Pi.single_eq_of_ne hj,Pi.zero_apply]
  exact High.zero _ _

lemma main_var (p : Labels) :
    Main ((fun _ : Labels => (Polynomial.X : P)) • unitRow Family 0) p 2 (axis 0) := by
  intro j
  have hv : High Polynomial.X 0 2 1 := by
    simpa [High,pad] using Top.monomial 2
  have hh := hv.mul (m := 0) (main_unit 0 p j)
  rw [one_mul] at hh
  exact hh


end Connection
end Field
end Spectral
end Heat.Flows
