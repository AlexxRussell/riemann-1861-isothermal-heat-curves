module

public import Heat.Helmholtz.StiffResponse

@[expose] public section

/-! The complex quartic and sextic of the marked chart in batched form. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

variable {D : Bundle p} {α : ℝ}

open ScalarJet (coupling weight pivot)
open Line (terms)
variable {A B H V : germs (p x)}

open Ray (Tensor Path Top packet)
open Conic (RingC)
open ScalarJet (P R)
variable {T : Tensor 5}

open Line (expand)
variable {ι : Type*} {U : ι → Batch p} {Y : ι → germs (p x)} {L : germs (p x)}

open ScalarJet (GA lift cvanish ell grow combine act contract)
open Ray (Firm Disc Stable Family valueC formal partialC)
variable {z : ComplexBatch p} {Q : ι → Ray.Family p}


def ellFam (p : Ω → Point) (i : Fin 3) : Ray.Family p := fun y => ell (p y) i
def sqFam (p : Ω → Point) (i : Fin 3 × Fin 3) : Ray.Family p := fun y => grow (ell (p y)) i
def cuFam (p : Ω → Point) (i : (Fin 3 × Fin 3) × Fin 3) : Ray.Family p :=
  fun y => grow (grow (ell (p y))) i

lemma stable_ell (i : Fin 3) : Stable s u x v n (ellFam p i) := by
  have hx := (Stable.X (s:=s) (u:=u) (x:=x) (v:=v) (n:=n)).mul Stable.X
  fin_cases i
  · convert Stable.one.sub hx using 1
    funext y
    simp [ellFam,ell,Ray.freeX,pow_two]
  · convert (Stable.scalar Firm.unitI).mul (Stable.one.add hx) using 1
    funext y
    have he : Ray.ii p y = QuadraticAlgebra.omega := by
      apply QuadraticAlgebra.ext <;> simp [Ray.ii,ScalarJet.solid]
    simp [ellFam,ell,Ray.embedC,Ray.freeX,pow_two,he]
  convert (Stable.one.add Stable.one).mul
    (Stable.X (s:=s) (u:=u) (x:=x) (v:=v) (n:=n)) using 1
  funext y
  simp [ellFam,ell,Ray.freeX,one_add_one_eq_two]

lemma stable_sq (i : Fin 3 × Fin 3) : Stable s u x v n (sqFam p i) :=
  (stable_ell i.2).mul (stable_ell i.1)

lemma stable_cu (i : (Fin 3 × Fin 3) × Fin 3) : Stable s u x v n (cuFam p i) :=
  (stable_ell i.2).mul (stable_sq i.1)

def polynomial (D : Bundle p) : Ray.Family p := fun y => (D.field y).pol
def cubicForm (D : Bundle p) : Ray.Family p := fun y => (D.field y).rad

lemma decomposition (D : Bundle p) : polynomial D =
    ∑ i, Ray.embedC (Ray.raiseReal (D.P i)) * sqFam p i := by
  funext y
  simp only [polynomial,ScalarJet.Field.pol,ScalarJet.contract,Finset.sum_apply,Pi.mul_apply,Ray.embedC,
    Ray.raiseReal,D.quad,sqFam]

lemma stable_pol (h : Visible s D k) : Stable s u x v 2 (polynomial D) := by
  rw [decomposition]
  exact Stable.sum (fun i =>
    (Stable.scalar (Firm.lift (Disc.of_jet (h.square i)))).mul (stable_sq i))

end Stiff

end Heat.Helmholtz.Rational
