module

public import Heat.Flows.ConnectionProfile
public import Heat.Flows.ShiftSequence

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


namespace Jet
variable {R : Type} [CommRing R]

abbrev Stream (R : Type) := ℕ → R
abbrev Track (p : Labels) := Stream (germs p)

def operate (a : Polynomial R) : Module.End R (Stream R) := aeval (Shift.step R) a

def contract (r : Four (Polynomial R)) (z : Four (Stream R)) : Stream R :=
  ∑ i, operate (r i) (z i)

variable {u w : Track p} {x y : Stream R} {r s : Four (Polynomial R)} {z : Four (Stream R)}

@[simp] lemma op_C (a : R) (x : Stream R) : operate (C a) x = a • x := Shift.C_apply a x

@[simp] lemma op_X (x : Stream R) : operate Polynomial.X x = fun j => x (j+1) := Shift.X_apply x

@[simp] lemma op_add (a b : Polynomial R) (x : Stream R) :
    operate (a+b) x = operate a x + operate b x := Shift.add a b x

@[simp] lemma op_mul (a b : Polynomial R) (x : Stream R) :
    operate (a*b) x = operate a (operate b x) := Shift.mul a b x

@[simp] lemma op_zero (x : Stream R) : operate 0 x = 0 := Shift.zero_left x

@[simp] lemma unit (z : Four (Stream R)) (i : Fin 4) :
    contract (unitRow (Polynomial R) i) z = z i := by
  rw [contract,Finset.sum_eq_single i]
  · rw [unitRow,Pi.single_eq_same,operate,map_one]
    rfl
  · intro j _ h
    rw [unitRow,Pi.single_eq_of_ne h,op_zero]
  simp

lemma add (r s : Four (Polynomial R)) (z : Four (Stream R)) :
    contract (r+s) z = contract r z + contract s z := by
  simp only [contract,Pi.add_apply,op_add,Finset.sum_add_distrib]

lemma scale (a : Polynomial R) (r : Four (Polynomial R)) (z : Four (Stream R)) :
    contract (a • r) z = operate a (contract r z) := by
  simp only [contract,Pi.smul_apply,smul_eq_mul,op_mul,map_sum]

end Jet

end Connection
end Field
end Spectral
end Heat.Flows
