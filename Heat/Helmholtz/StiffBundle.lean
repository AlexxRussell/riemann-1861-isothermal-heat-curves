module

public import Heat.Helmholtz.StiffSignal

@[expose] public section

/-! Batch identities for the triangular scalar field and the analytic profile chain. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}


structure Bundle (p : Ω → Point) where
  spec : Ω → Cylinder.Spec
  field : ∀ y, ScalarJet.Field (spec y) (p y)

namespace Bundle

variable (D : Bundle p)

def mu (y : Ω) := (D.spec y).μ
def nu (y : Ω) := (D.spec y).ν
def sigma (y : Ω) := (D.spec y).σ
def eta (y : Ω) := (D.spec y).η
def delta (y : Ω) := (D.spec y).δ
def r : Batch p := fun y => (D.field y).r
def b : Batch p := fun y => (D.field y).b
def X (j : ℕ) : Batch p := fun y => (D.field y).F j
def W : Batch p := gram D.r D.r
def Q : Batch p := const p D.delta - const p D.eta * D.X 1

lemma kinetic (y : Ω) : D.W y = ScalarJet.kinetic (D.r y) := by
  simp only [W,gram,dotProduct,ScalarJet.kinetic,vector,d,Pi.mul_apply,Fin.sum_univ_three,
    Pi.add_apply,sq]

lemma drift : lap D.r = const p D.mu * D.r + const p D.eta * D.b :=
  funext fun y => (D.field y).drift

lemma wave : lap D.b = const p D.nu * D.b :=
  funext fun y => (D.field y).wave

lemma chain (i : Fin 3) (j : ℕ) : d i (D.X j) = D.X (j+1)*d i D.r :=
  funext fun y => (D.field y).chain j (axis i)

lemma lap_chain (j : ℕ) : lap (D.X j) = D.X (j+2)*D.W + D.X (j+1)*lap D.r := by
  funext y
  rw [Pi.add_apply,Pi.mul_apply,Pi.mul_apply,D.kinetic]
  exact chain_lap _ _ _ _ ((D.field y).chain j) ((D.field y).chain (j+1))

lemma energy :
    D.X 2 * D.W = const p D.sigma * D.X 0 - const p D.mu * D.r * D.X 1 + D.Q * D.b := by
  funext y
  rw [Pi.mul_apply,D.kinetic]
  exact (D.field y).energy

lemma pressure : Good (readAt p) D.Q :=
  fun y => by
    have hi := congrArg (evaluate (p y)) (D.field y).invert
    rw [map_mul,map_one] at hi
    exact right_ne_zero_of_mul_eq_one hi

lemma regular : Good (readAt p) D.W := by
  intro y
  change evaluate (p y) (D.W y) ≠ 0
  rw [D.kinetic]
  exact (D.field y).regular

end Bundle

end Stiff

end Heat.Helmholtz.Rational
