module

public import Heat.Flows.CrossedWitness

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace Crossed
open Heat.Weighted
variable {c : Point} {ρ : ℝ} {θ : Scalar}

def transverse (c : Point) := Polar.angle (reflect c) ∘ reflect

variable (hr : 0 < ρ) (hx : ρ ≤ r c) (hz : ρ ≤ r (reflect c)) (hi : IsOpen I)
include hr hx hz hi

theorem basic_heat (hj : IsConnected I) (he : Six.Pencil.Fits (ball c ρ) r (transverse c) E) :
    solves (ball c ρ) E I u ↔ Solutions (ball c ρ) I r (transverse c) u := by
  have H := frame hr hx hz
  exact classification H.chart ⟨⟨_,mem_ball hr⟩,preconnected_ball _ _⟩ H.away hi hj he

/-- On a ball missing both axes, no assumption on the connectivity of
angle levels is needed to classify all the classical heat solutions. -/
theorem complete (hj : IsConnected I) :
    (ClassicalOn (ball c ρ) I u ∧
      (∀ t ∈ I, basicOnArcs r (transverse c) (ball c ρ) (u t)) ↔
        Solutions (ball c ρ) I r (transverse c) u) ∧
    (ClassicalOn (ball c ρ) I u ∧
      (∀ t ∈ I, basicOnFibres r (transverse c) (ball c ρ) (u t)) ↔
        Solutions (ball c ρ) I r (transverse c) u) := by
  refine ⟨?_,basic_heat hr hx hz hi hj Six.Pencil.Fits.full⟩
  rw [← basic_heat hr hx hz hi hj Six.Pencil.Fits.arc,solves]
  simp only [arcs_iff]

theorem system (ht : I.Nonempty) :
    Snapshot.System (ball c ρ) I r (transverse c) (witness (Polar.angle (reflect c))) ∧
      ∀ t ∈ I, basicOnFibres r (transverse c) (ball c ρ) (witness (Polar.angle (reflect c)) t) :=
  (frame hr hx hz).spanning_system (preconnected_ball _ _) hi ht

theorem dimension (ht : I.Nonempty) (he : Six.Pencil.Fits (ball c ρ) r (transverse c) E) :
    ¬ FiniteDimensional ℝ (Fields.space (open_ball c ρ) hi E) :=
  (frame hr hx hz).infinite ⟨_,mem_ball hr⟩ hi ht he

end Crossed
end Transnormal
end Heat.Flows
