module

public import Heat.Helmholtz.StiffLocal

@[expose] public section

/-! Three fixed polynomial tests suffice for all ordinary charts, including both mark multiplicities. -/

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

open Ray (cart atCart)
variable {D : Bundle p} {z : ComplexBatch p} {b : Bool}

open Realize (Send Transfer)
variable {φ : Transfer s o} {T : Slot → germs o} {y : Slot → ℝ}

open Null (atPoint)
open Fiber.Envelope (shear_ana)
open Metric (ball)
variable {a b' c l : Scalar} {S : Cylinder.Spec} {G : ℝ → ℝ} {U : Set Point} {ε : ℝ}


open ScalarJet (GA)

abbrev Branch := Option Bool

def Valid (A : ScalarJet.Field S o) (z : GA o) : Branch → Prop
  | none => A.Test ∧ z = 0
  | some false => ScalarJet.Simple A z
  | some true => ScalarJet.Double A z

def waves (A : ScalarJet.Field S o) : Fin 3 → germs o :=
  ![A.r - Null.const o S.k * A.b, A.b, A.F 0 + Null.const o S.d * A.b]

def rates (S : Cylinder.Spec) (o : Point) : Fin 3 → germs o :=
  ![Null.const o S.μ,Null.const o S.ν,Null.const o S.σ]

structure Seed (b : Branch) where
  center : Point
  data : Cylinder.Spec
  field : ScalarJet.Field data center
  point : GA center
  valid : Valid field point b
  good : evaluate center (Ray.detector (rates data center) (waves field)) ≠ 0

def gather (b : Branch) : Bundle (Seed.center (b:=b)) where
  spec := Seed.data
  field := Seed.field

def marks (b : Branch) : ComplexBatch (Seed.center (b:=b)) := Seed.point

lemma allowed (b : Branch) : Admissible (gather b) (marks b) := by
  rcases b with _ | (_|_)
  · exact Or.inl ⟨fun x => x.valid.1,funext fun x => x.valid.2⟩
  · exact Or.inr ⟨false,fun x => x.valid⟩
  exact Or.inr ⟨true,fun x => x.valid⟩

lemma gate (b : Branch) :
    Good (readAt (Seed.center (b:=b))) (Ray.gateAt (gather b).source) :=
  fun x => x.good

def atlas (b : Branch) := state (gather b) (marks b)

theorem realization (b : Branch) : Ray.Checked (atlas b) guard Local :=
  checked (allowed b) (gate b)

end Stiff

end Heat.Helmholtz.Rational
