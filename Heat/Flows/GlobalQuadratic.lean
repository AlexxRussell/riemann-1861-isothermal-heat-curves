module

public import Heat.Flows.QuadraticConverse
public import Heat.Flows.ChordExpansion
public import Heat.Flows.WitnessTransport

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic

variable {f g : Scalar} {a b : ℝ} {B : Set Point}

/-- An upper bound on the arc ranks and a single variation anywhere
on a full fibre already force the complete list. -/
theorem necessity (hf : OfDegreeTwo f a) (hg : OfDegreeTwo g b) (h : Test f g) :
    Listed f g := by
  rw [← hf.recognize,← hg.recognize] at h ⊢
  exact Form.necessity _ _ h

/-- The two rank conventions give exactly the same classification. -/
theorem classification (hf : OfDegreeTwo f a) (hg : OfDegreeTwo g b)
    (ho : IsOpen B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (hr : ∀ x ∈ B, regular f g x) :
    ((∀ x ∈ B, arcRank f g B x = 2) ↔ Listed f g) ∧
    ((∀ x ∈ B, globalRank f g B x = 2) ↔ Listed f g) := by
  rw [← hf.recognize,← hg.recognize] at hr ⊢
  exact Form.classification _ _ ho hc hn hr

theorem analytic_descent (hf : OfDegreeTwo f a) (hg : OfDegreeTwo g b)
    (ho : IsOpen B) (hc : Convex ℝ B) (hr : ∀ x ∈ B, regular f g x)
    {u : Scalar} (hu : AnalyticOnNhd ℝ u B) (he : basicOnArcs f g B u) :
    ∃ F : Labels → ℝ, (∀ q ∈ pair f g '' B, ContDiffAt ℝ 2 F q) ∧
      ∀ x ∈ B, u x = F (pair f g x) :=
  global_profile ho (fun _ _ => hf.smooth.contDiffAt) (fun _ _ => hg.smooth.contDiffAt)
    hr (fun _ hx => (hu _ hx).contDiffAt)
    (fun _ hx _ hy => descent ho hc hf hg hr hu he hx hy)

/-- Question 9.2 for real quadratic labels on an arbitrary regular
ball. The normal form is global and independent of the ball. The
same caloric witness works for all nonempty open time intervals.
Any spatially analytic arc-basic slice descends to one profile. -/
theorem global_quadratic (hf : OfDegreeTwo f a) (hg : OfDegreeTwo g b)
    (p : Point) {r : ℝ} (hp : 0 < r) (hr : ∀ x ∈ ball p r, regular f g x) :
    ((∀ x ∈ ball p r, arcRank f g (ball p r) x = 2) ↔ Listed f g) ∧
    ((∀ x ∈ ball p r, globalRank f g (ball p r) x = 2) ↔ Listed f g) ∧
    (Listed f g → ∃ u, Caloric u ∧ ContDiff ℝ 2 (Function.uncurry u) ∧
      (∀ t, basicOnFibres f g (ball p r) (u t)) ∧
      ∀ I : Set ℝ, IsOpen I → I.Nonempty → ∀ x ∈ ball p r, Spanning u I x) ∧
    (∀ u : Scalar, AnalyticOnNhd ℝ u (ball p r) → basicOnArcs f g (ball p r) u →
      ∃ F : Labels → ℝ, (∀ q ∈ pair f g '' ball p r, ContDiffAt ℝ 2 F q) ∧
        ∀ x ∈ ball p r, u x = F (pair f g x)) := by
  have ho := open_ball p r
  have hc := convex_physical_ball p r
  have hh := classification hf hg ho hc ⟨p,mem_ball hp⟩ hr
  exact ⟨hh.1,hh.2,fun h => h.realized hf.smooth hg.smooth p r hr,
    fun _ hu he => analytic_descent hf hg ho hc hr hu he⟩

end Quadratic
end Heat.Flows
