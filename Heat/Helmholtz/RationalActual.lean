module

public import Heat.Helmholtz.RationalClosed

@[expose] public section

/-! The actual 87 germ entries attached to a patch, and their unification over arbitrary collections of such patches. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

open Recovery (ChartType Slots Indices)
variable {H : Family p}

structure Record (k : ChartType) where
  point : Point
  first : Scalar
  second : Scalar
  third : Scalar
  μ : ℝ
  ν : ℝ
  σ : ℝ
  cover : Recovery.Cover k first second third μ ν σ point

variable {k : ChartType}

def Record.profile (R : Record k) :=
  Recovery.table R.cover.ordinary.submersion R.cover.analytic

lemma Record.eigen (R : Record k) :
    Line.lap (R.profile 0 0) = Null.const R.point R.σ * R.profile 0 0 := by
  rw [profile,Recovery.table_at]
  exact Line.eigen_of (R.cover.analytic.comp R.cover.ordinary.submersion.pair_ana)
    ((R.cover.ordinary.equivalence R.cover.analytic).mpr R.cover.equation)

def gather (r : Ω → Record k) : Family (fun x => (r x).point) where
  X := ⟨fun x => k.law (r x).μ (r x).ν, fun x => (r x).cover.model,
    fun x => (r x).cover.system⟩
  k := k
  μ := fun x => (r x).μ
  ν := fun x => (r x).ν
  σ := fun x => (r x).σ
  law := fun _ => rfl
  F := fun i j x => (r x).profile i j
  mode := ⟨fun i j t => funext fun x => Recovery.table_tracks
    (r x).cover.ordinary.submersion (r x).cover.analytic i j t,
    funext fun x => (r x).eigen⟩

def Record.entries (R : Record k) (j : Index) := state (gather (fun _ : Unit => R)) j ()

lemma gather_at (r : Ω → Record k) (x : Ω) (j : Index) :
    state (gather r) j x = (r x).entries j := by
  rcases j with i|⟨b,q⟩|⟨i,e⟩|i
  · fin_cases i <;> rfl
  · cases b <;> rcases q with _|i|e <;> rfl
  · fin_cases i <;> rfl
  fin_cases i <;> rfl

end Heat.Helmholtz.Rational
