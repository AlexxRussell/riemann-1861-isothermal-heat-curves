module

public import Heat.Flows.HelixChart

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

namespace Helix
open Heat.Weighted Polar
variable {θ : Scalar} {c : Point} {ρ : ℝ}

variable (hr : 0 < ρ) (hc : ρ ≤ r c) (hk : k ≠ 0) (hi : IsOpen I)
include hr hc hk

theorem rank_all (hx : x ∈ ball c ρ) :
    TwoRanks (scaled k (angle c)) (level k) (ball c ρ) x :=
  ranks (branch hr hc) hx hk

def flowAt (c : Point) (k : ℝ) (v : Coeff 4) :=
  solution (fourth (k^2)) (scaled k (angle c)) (level k) v

omit hr hc hk in
theorem formula (c : Point) (k : ℝ) (v : Coeff 4) (t : ℝ) (x : Point) :
    flowAt c k v t x = v 0 + v 2*level k x +
      exp (k^2*t)*scaled k (angle c) x * (v 1 + (level k x-2*k^2*t)*v 3) :=
  fourth_solution _ _ _ _ _ _

include hi

/-- The order of coordinates in the chart is (q,p), so p is the
coordinate in which the heat solutions have degree at most one. -/
theorem complete (hj : IsConnected I)
    (he : Six.Pencil.Fits (ball c ρ) (scaled k (angle c)) (level k) E) :
    (solves (ball c ρ) E I u ↔ ∃! v : Coeff 4, Snapshot.Agrees (ball c ρ) I u (flowAt c k v)) ∧
      Dimension (ball c ρ) I (solves (ball c ρ) E I) 4 := by
  have H := chart (branch hr hc) hk
  have hB : IsConnected (ball c ρ) := ⟨⟨_,mem_ball hr⟩,preconnected_ball _ _⟩
  exact ⟨classification H hB he hi hj,dimension H hB he hi hj⟩

theorem spans (ht : I.Nonempty) (hx : x ∈ ball c ρ) (v : Coeff 4) :
    Spanning (flowAt c k v) I x ↔
      (v 1+level k x*v 3 ≠ 0 ∨ v 3 ≠ 0) ∧ (v 2 ≠ 0 ∨ scaled k (angle c) x*v 3 ≠ 0) ∧
      (v 3 ≠ 0 ∨ v 2 ≠ 0) :=
  fourth_spans (chart (branch hr hc) hk) ⟨⟨_,mem_ball hr⟩,preconnected_ball _ _⟩ hi ht hx
    (pow_ne_zero _ hk) v

theorem witness (ht : I.Nonempty) :
    Snapshot.System (ball c ρ) I (scaled k (angle c)) (level k)
      (fun t x => level k x + exp (k^2*t)*scaled k (angle c) x) ∧
    ∀ t ∈ I, basicOnFibres (scaled k (angle c)) (level k) (ball c ρ)
      (fun x => level k x + exp (k^2*t)*scaled k (angle c) x) := by
  have hh := fourth_system (chart (branch hr hc) hk)
    ⟨⟨_,mem_ball hr⟩,preconnected_ball _ _⟩ hi ht (pow_ne_zero _ hk)
  have he : solution (fourth (k^2)) (scaled k (angle c)) (level k) fourthWitness =
      fun t x => level k x + exp (k^2*t)*scaled k (angle c) x :=
    funext fun _ => funext fun _ => fourth_witness_eq _ _ _ _ _
  rw [he] at hh
  exact hh

omit hi in
theorem regime : Snapshot.Regime.I.holds (scaled k (angle c)) (level k) (ball c ρ) :=
  Transnormal.regime (chart (branch hr hc) hk) (witness hr hc hk isOpen_univ univ_nonempty).1

end Helix
end Translation
end Transnormal
end Heat.Flows
