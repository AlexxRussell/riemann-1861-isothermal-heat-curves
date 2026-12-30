module

public import Heat.Helmholtz.EllipticDagger

@[expose] public section

/-! Passing between real and complex germs and evaluating the spatial tensors at their centre. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

variable {p : Point} {f g h k l m u v w z : Q p} {A B C D E F N T L : V p}
  {i j : Fin 3} {a b : germs p}

open Recovery (Model Law System Rows)
open Singular (Vec3 Mat3)
open Roots (vec mat)

variable {M : Law} {X Y : Model p} {U W : Umbilic.Vec p}

def realV (U : Umbilic.Vec p) : V p := fun i => emb p (U i)
def value (A : V p) : Vec3 ℂ := fun i => ev p (A i)

lemma ev_realV (U : Umbilic.Vec p) : value (realV U) = vec (Singular.seed U) :=
  funext fun i => ev_emb (U i)

lemma G_real (a : germs p) : G (emb p a) = realV (Line.grad a) := funext (G_emb a)

lemma real_dot (U W : Umbilic.Vec p) : realV U ⬝ᵥ realV W = emb p (U ⬝ᵥ W) := by
  simp only [realV,dotProduct,map_mul,map_sum]

lemma real_cross (U W : Umbilic.Vec p) : realV U ⨯₃ realV W = realV (U ⨯₃ W) := by
  funext i
  fin_cases i <;> simp [realV,crossProduct]

lemma ev_real (a : germs p) : value (G (emb p a)) = vec (Singular.seed (Line.grad a)) := by
  rw [G_real,ev_realV]

lemma value_dot (A B : V p) : ev p (A ⬝ᵥ B) = value A ⬝ᵥ value B := by
  simp only [value,dotProduct,map_mul,map_sum]

lemma value_cross (A B : V p) : value (A ⨯₃ B) = value A ⨯₃ value B := by
  funext i
  fin_cases i <;> simp [value,crossProduct]

lemma value_add (A B : V p) : value (A+B) = value A + value B := funext fun _ => map_add _ _ _
lemma value_sub (A B : V p) : value (A-B) = value A - value B := funext fun _ => map_sub _ _ _
lemma value_smul (f : Q p) (A : V p) : value (f • A) = ev p f • value A :=
  funext fun _ => map_mul _ _ _

lemma hess_sum (f : Q p) (A B : V p) :
    hess f A B = ∑ i, ∑ j, A i*(G (G f j) i * B j) := by
  simp only [hess,move,along,dotProduct,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]

lemma value_hess (a : germs p) (A B : V p) :
    ev p (hess (emb p a) A B) =
      Singular.bil (mat (Singular.derivative (Line.grad a))) (value A) (value B) := by
  simp only [hess_sum,Singular.bil_sum,G_emb,map_sum,map_mul,ev_emb,Singular.derivative,
    value,mat,vec]

end Heat.Helmholtz.Elliptic
