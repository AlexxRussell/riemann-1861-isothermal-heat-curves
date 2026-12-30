module

public import Heat.Flows.ConformalChart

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


namespace Translation
variable {l m n z : ℝ → ℝ} {k d μ α β γ δ : ℝ} {v w : Coeff 4}

namespace Conformal
open Heat.Weighted
variable {ζ j j' : ℂ → ℂ} {D : ℂ} {c : Point} {ρ : ℝ}

def flowAt (k : ℝ) (D : ℂ) (ζ : ℂ → ℂ) (v : Coeff 4) (t : ℝ) (x : Point) :=
  v 0 + v 1*level ζ x + label D k ζ x*v 2 +
      v 3 * exp (4*k^2*t) * label D k ζ x * exp (-2*k*level ζ x)

namespace Branch
variable (h : Branch B d k D ζ) (hc : IsConnected B) (hi : IsOpen I)
include h

lemma formula (v : Coeff 4) :
    solution (third d k h.scale.ne' h.frequency) (level ζ) (label D k ζ) v = flowAt k D ζ v :=
  funext fun _ => funext fun _ => third_solution _ _ _ _ _ _ _

include hc hi

theorem complete (hj : IsConnected I) (he : Six.Pencil.Fits B (level ζ) (label D k ζ) E) :
    (solves B E I u ↔ ∃! v : Coeff 4, Snapshot.Agrees B I u (flowAt k D ζ v)) ∧
      Dimension B I (solves B E I) 4 := by
  refine ⟨?_,dimension h.chart hc he hi hj⟩
  simp_rw [← h.formula]
  exact classification h.chart hc he hi hj

theorem spans (ht : I.Nonempty) (hx : x ∈ B) (v : Coeff 4) :
    Spanning (flowAt k D ζ v) I x ↔ v 3 ≠ 0 ∧ v 1 + 2*k*label D k ζ x*v 2 ≠ 0 := by
  rw [← h.formula]
  exact third_spans h.chart hc hi ht hx v

theorem witness (ht : I.Nonempty) :
    Snapshot.System B I (level ζ) (label D k ζ)
      (fun t x => level ζ x + exp (4*k^2*t)*label D k ζ x*exp (-2*k*level ζ x)) ∧
      ∀ t ∈ I, basicOnFibres (level ζ) (label D k ζ) B
        (fun x => level ζ x + exp (4*k^2*t)*label D k ζ x*exp (-2*k*level ζ x)) := by
  have hh := third_system h.chart hc hi ht
  have he : solution (third d k h.scale.ne' h.frequency) (level ζ) (label D k ζ) thirdWitness =
      fun t x => level ζ x + exp (4*k^2*t)*label D k ζ x*exp (-2*k*level ζ x) :=
    funext fun _ => funext fun _ => third_witness_eq _ _ _ _ _ _
  rw [he] at hh
  exact hh

omit hi in
theorem regime : Snapshot.Regime.I.holds (level ζ) (label D k ζ) B :=
  Transnormal.regime h.chart (h.witness hc isOpen_univ univ_nonempty).1

end Branch

end Conformal
end Translation
end Transnormal
end Heat.Flows
