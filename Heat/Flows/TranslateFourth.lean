module

public import Heat.Flows.TranslateSignal
public import Heat.Flows.TranslateThird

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

lemma fourth_solution (μ : ℝ) (a b : Scalar) (v : Coeff 4) (t : ℝ) (x : Point) :
    solution (fourth μ) a b v t x = v 0 + v 2*b x +
      exp (μ*t)*a x*(v 1+(b x-2*μ*t)*v 3) := by
  simp [solution,slice,form,evolve,fourth]
  ring

lemma fourth_det (μ : ℝ) (v : Coeff 4) (s y t r : ℝ) :
    determinant (fourth μ) v s y t r =
      signal μ (v 1+y*v 3) (-2*μ*v 3) (v 2) (s*v 3) t r := by
  simp [determinant,xSlope,ySlope,fourth,evolve,signal]
  ring

theorem fourth_spans (h : Chart (fourth μ) B a b) (hc : IsConnected B)
    (hi : IsOpen I) (ht : I.Nonempty) (hx : x ∈ B) (hm : μ ≠ 0) (v : Coeff 4) :
    Spanning (solution (fourth μ) a b v) I x ↔
      (v 1+b x*v 3 ≠ 0 ∨ v 3 ≠ 0) ∧ (v 2 ≠ 0 ∨ a x*v 3 ≠ 0) ∧ (v 3 ≠ 0 ∨ v 2 ≠ 0) := by
  rw [spans_iff h hc hi hx]
  have he : -2*μ*v 3 ≠ 0 ↔ v 3 ≠ 0 := by simp [hm]
  simp only [fourth_det]
  rw [signal_iff hi ht hm,he]

def fourthWitness : Coeff 4 := ![0,1,1,0]

theorem fourth_system (h : Chart (fourth μ) B a b) (hc : IsConnected B)
    (hi : IsOpen I) (ht : I.Nonempty) (hm : μ ≠ 0) :
    Snapshot.System B I a b (solution (fourth μ) a b fourthWitness) ∧
      ∀ t ∈ I, basicOnFibres a b B (solution (fourth μ) a b fourthWitness t) := by
  apply system h hc hi
  intro x hx
  exact (spans_iff h hc hi hx _).mp
    ((fourth_spans h hc hi ht hx hm _).mpr (by simp [fourthWitness]))

theorem fourth_witness_eq (μ : ℝ) (a b : Scalar) (t : ℝ) (x : Point) :
    solution (fourth μ) a b fourthWitness t x = b x + exp (μ*t)*a x := by
  simp [fourth_solution,fourthWitness]

end Translation
end Transnormal
end Heat.Flows
