module

public import Heat.Helmholtz.RealizeBall

@[expose] public section

/-! Local triple reconstruction with the prescribed 87-coordinate germ and marked eigenvalues. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

open Null (germs)
open Line (evaluate)
variable {Ω I J : Type*} {p : Ω → Point} {o : Point} {s : I → Batch p}
  {f g : Batch p} {i : Fin 3}

variable {L : System87} {u : Index → Batch p}

open Recovery (ChartType Slots Indices)
variable {k : ChartType} {l : Fin 4} {y : Index → ℝ}

variable {H : Family p} {φ : Transfer s o} {t : Index → germs o}
  {a b c : germs o}

open Fiber (Submersion NormalizedLine Ordinary parameter)
variable {A B C : Scalar} {F : Labels → ℝ} {M : Recovery.Law}

variable {X : ℕ → ℕ → Batch p} {Y : Recovery.Rows o}

variable {σ : ℝ} {P : Recovery.Patch M A B C σ o}

open Umbilic (walk transport)
open Singular (gramVec alongGram secondGram)
variable {μ ν : ℝ} {W : Recovery.Model o}

def Distinct (y : Index → ℝ) :=
  rate y 0 ≠ rate y 1 ∧ rate y 0 ≠ rate y 2 ∧ rate y 1 ≠ rate y 2

def Local (k : ChartType) (y : Index → ℝ) (o : Point) (t : Index → germs o) :=
  ∃ A B C, ∃ P : Recovery.Cover k A B C (rate y 0) (rate y 1) (rate y 2) o,
    (record P).entries = t ∧ ∃ ε > 0,
      Triple (Metric.ball o ε) A B C (rate y 0) (rate y 1) (rate y 2) ∧
      pairRank (Metric.ball o ε) A B = 2

lemma local_iff (hd : Distinct y) : Local k y o t ↔ Genuine k y o t := by
  constructor
  · rintro ⟨A,B,C,P,h,_⟩
    exact ⟨A,B,C,P,h⟩
  rintro ⟨A,B,C,P,h⟩
  exact ⟨A,B,C,P,h,ball P hd⟩

theorem local_triples (k : ChartType) (l : Fin 4) :
    ∃ L : System87, ∃ Q : Finset (Poly Index),
      (∀ R : Record k, Test R.cover.model l → Admissible L Q (values R)) ∧
      ∀ o y, Distinct y → (Admissible L Q y ↔
        ∃! t : Index → germs o, Solution L o y t ∧ Preserves L (atlas k l) t ∧ Local k y o t) := by
  obtain ⟨L,Q,hm,h⟩ := finite_charts k l
  refine ⟨L,Q,hm,fun o y hd => ?_⟩
  simp only [local_iff hd]
  exact h o y

end Realize

end Heat.Helmholtz.Rational
