module

public import Heat.Flows.ReducedGlobal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}

open FiniteHeat
variable {B U : Set Point} {a b : Scalar} {x : Point} {E : Point → Point → Prop} {I : Set ℝ}
    {A H : Labels → Point} {W V : Labels → Labels} {F G : Labels → ℝ} {ho : IsOpen B}

/-- The zero-residual branch preserves every transverse solution germ
through the entire sequence of Laplacians. The other branch gives a
single finite-dimensional global heat space on any open interval, with
unique extension to all real times. -/
theorem dichotomy (h : Patch B U E a b A H W V) (hp : p ∈ pair a b '' U)
    (ho : IsOpen B) (hc : IsPreconnected B)
    (ha : AnalyticAt ℝ A p) (hh : AnalyticAt ℝ H p)
    (hw : AnalyticAt ℝ W p) (hv : AnalyticAt ℝ V p)
    (he : (H p 1)^2 < H p 0 * H p 2) :
    (flat (remainder A H W V p) ∧ ∀ g : germs p,
      ((normalized H V).coeff p).transverse g = 0 → ∀ j : ℕ,
      ((normalized H V).coeff p).transverse
        (((evolution A W (normalized H V)).coeff p).op^[j] g) = 0) ∨
    (¬ flat (remainder A H W V p) ∧
      FiniteDimensional ℝ (core ho E) ∧ Module.finrank ℝ (core ho E) ≤ 6 ∧
      ∀ I : Set ℝ, IsOpen I → IsPreconnected I → I.Nonempty →
        Dimension B I (solves B E I) (Module.finrank ℝ (core ho E)) ∧
        ∀ u, solves B E I u → ∃ v, solves B E univ v ∧ Snapshot.Agrees B I u v ∧
          (∀ t : ℝ, ∀ x ∈ B, AnalyticAt ℝ (Function.uncurry v) (t,x)) ∧
          ∀ w, solves B E univ w → Snapshot.Agrees B I u w → Snapshot.Agrees B univ w v) := by
  by_cases hr : flat (remainder A H W V p)
  · exact Or.inl ⟨hr,fun _ hg j => Coeff.preserves hr hg j⟩
  obtain ⟨hfd,hb⟩ := h.definite hp ho hc ha hh hw hv he hr
  exact Or.inr ⟨hr,hfd,hb,fun _ hi hj hn =>
    ⟨dimension ho E hi hj hn,fun _ hu => continues ho E hi hj hn hu⟩⟩

end Reduced
end Heat.Flows
