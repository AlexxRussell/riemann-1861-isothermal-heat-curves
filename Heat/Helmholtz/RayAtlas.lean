module

public import Heat.Helmholtz.RayLocal

@[expose] public section

/-! Universal assembly over all real Helmholtz triples satisfying the open and homogeneous seven-row tests. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Realize (Domain Solution Preserves Starts Graph Send Transfer Augment extend)
variable {K : Type} {L : SystemN K} {z : K → Batch p}
  {o : Point} {y : K → ℝ} {t : K → germs o}

variable {D : Source p} {φ : Transfer s o}
  {U : Fin 3 → germs o} {a b c : germs o} {T : Coordinate n → germs o}

variable {A B C : Scalar} {μ ν σ : ℝ} {S : Set Point}

structure Seed where
  center : Point
  wave : Fin 3 → germs center
  μ : Fin 3 → ℝ
  eigen : ∀ i, Line.Eigen (μ i) (wave i)
  jac : Conic.jac wave = 0
  good : evaluate center (detector (fun i => Null.const center (μ i)) wave) ≠ 0

def ofTriple (ho : IsOpen S) (hp : o ∈ S) (ht : Triple S A B C μ ν σ) (hr : Ordinary A B C o) :
    Seed where
  center := o
  wave := Line.input ho hp ht
  μ := ![μ,ν,σ]
  eigen := Line.input_wave ho hp ht
  jac := Line.input_rank ho hp ht
  good := (detect (Reg.eigen_analytic ho ht.first _ hp) (Reg.eigen_analytic ho ht.second _ hp)
    (Reg.eigen_analytic ho ht.third _ hp) (r := fun i => Null.const o (![μ,ν,σ] i))
    (μ:=μ) (ν:=ν) (σ:=σ) rfl rfl rfl).mpr ⟨ht.distinct,hr⟩

def collect (r : Ω → Seed) : Source (fun x => (r x).center) where
  modes := fun i x => (r x).wave i
  rates := fun i x => (r x).μ i
  eigen := fun i => funext fun x => (r x).eigen i
  zero := funext fun x => (jacobian_at _ x).trans (r x).jac

abbrev Decided := {r : Seed // Conic.Decisive r.wave}

def atlas := state (collect (fun r : Decided => r.val)) 12

theorem full_rank : Checked atlas (gate 12) (Local 12) :=
  recover_local (complete _ (fun x => x.property)) (fun x => x.val.good)

end Ray

end Heat.Helmholtz.Rational
