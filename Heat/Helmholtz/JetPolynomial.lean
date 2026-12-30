module

public import Heat.Helmholtz.JetContract

@[expose] public section

/-! Analytic families of the homogeneous quadratic and cubic in a finite chart of the null cone. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial

open Cylinder (Spec)
variable {p : Point} {s : Spec} {A B : Field s p} {n : ℕ} {ι : Type*}


def ell (p : Point) : Fin 3 → Polynomial (GA p) :=
  ![1-Polynomial.X^2,C QuadraticAlgebra.omega*(1+Polynomial.X^2),2*Polynomial.X]

def grow (q : ι → Polynomial (GA p)) (i : ι × Fin 3) : Polynomial (GA p) :=
  ell p i.2 * q i.1

def Field.pol (A : Field s p) := contract (grow (ell p)) A.quad
def Field.rad (A : Field s p) := contract (grow (grow (ell p))) A.cubic

lemma map_ell (p : Point) (i : Fin 3) : (ell p i).map (read p) = 2 * coord i := by
  have h : read p QuadraticAlgebra.omega = Complex.I := by
    apply Complex.ext <;> simp
  fin_cases i
  · change Polynomial.map (read p) (1 - Polynomial.X^2) =
      2 * (C (1/2) * (1-Polynomial.X^2))
    rw [Polynomial.map_sub,Polynomial.map_one,Polynomial.map_pow,Polynomial.map_X,
      ←mul_assoc,←map_ofNat (C : ℂ →+* RingC) 2,←map_mul]
    norm_num
  · change Polynomial.map (read p) (C QuadraticAlgebra.omega * (1 + Polynomial.X^2)) =
      2 * (C (Complex.I/2) * (1+Polynomial.X^2))
    rw [Polynomial.map_mul,Polynomial.map_add,Polynomial.map_one,Polynomial.map_pow,
      Polynomial.map_X,Polynomial.map_C,h,←mul_assoc 2,←map_ofNat (C : ℂ →+* RingC) 2,
      ←map_mul,show (2:ℂ)*(Complex.I/2) = Complex.I by ring]
  change Polynomial.map (read p) (2*Polynomial.X) = 2*Polynomial.X
  rw [Polynomial.map_mul,Polynomial.map_ofNat,Polynomial.map_X]

lemma map_contract [Fintype ι] {q : ι → Polynomial (GA p)} {t : ι → RingC} {c : RingC}
    (h : ∀ i, (q i).map (read p) = c * t i) (U : ι → germs p) :
    (contract q U).map (read p) = c * restrictSymbol t U := by
  simp only [contract,restrictSymbol,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    read_lift,h,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma map_pol (A : Field s p) : A.pol.map (read p) = 4 * P s.η (coupling A A) := by
  apply map_contract (t := extend coord)
  intro i
  simp only [grow,extend,Polynomial.map_mul,map_ell]
  ring

lemma map_rad (A : Field s p) : A.rad.map (read p) = 8 * R s.η (coupling A A) := by
  apply map_contract (t := extend (extend coord))
  intro i
  simp only [grow,extend,Polynomial.map_mul,map_ell]
  ring

structure Simple (A : Field s p) (z : GA p) : Prop where
  root : A.pol.eval z = 0
  shared : A.rad.eval z = 0
  ordinary : read p (A.pol.derivative.eval z) ≠ 0

structure Double (A : Field s p) (z : GA p) : Prop where
  root : A.pol.eval z = 0
  stationary : A.pol.derivative.eval z = 0
  ordinary : read p (A.pol.derivative.derivative.eval z) ≠ 0

end Heat.Helmholtz.ScalarJet
