module

public import Heat.Flows.JetSlope

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace JetSpace
open Thermal FiniteHeat Snapshot TopologicalSpace

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}
    {x : Point} {t : ℝ} {ho : IsOpen B} {hi : IsOpen I}

open Avoid

variable {a b : Scalar} {p v : Point} {d k : ℕ}


lemma lift_projection (h : Chart B a b) {S : Labels → Point} {q : Labels}
    (hs : S q ∈ B) (hd : ContDiffAt ℝ 2 S q)
    (he : ∀ᶠ y in 𝓝 q, pair a b (S y) = y) (v : Labels) :
    Fixed.projection a b (S q) (fderiv ℝ S q v) = v := by
  have he' : pair a b ∘ S =ᶠ[𝓝 q] id := he
  have hh := he'.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp q (pair_diff ((h.left _ hs).differentiableAt (by decide))
    ((h.right _ hs).differentiableAt (by decide))) (hd.differentiableAt (by decide)),
    fderiv_id] at hh
  rw [←congrFun (Fixed.derivative (h.left _ hs) (h.right _ hs))]
  exact congrArg (fun T : Labels →L[ℝ] Labels => T v) hh

structure Regular (B : Set Point) (a b : Scalar) (L D : Point → Point) (z : Point) : Prop where
  loc : L z ∈ B
  genuine : Fixed.direction a b (L z) (D z)
  position : DifferentiableAt ℝ L z
  vector : DifferentiableAt ℝ D z

theorem lifted (h : Chart B a b) {S : Labels → Point} {q : Labels} {e : ℝ → Labels}
    (hs : S q ∈ B) (hd : ContDiffAt ℝ 2 S q)
    (he : ∀ᶠ y in 𝓝 q, pair a b (S y) = y)
    (hg : Differentiable ℝ e) (hn : ∀ s, e s ≠ 0) (s : ℝ) :
    ∀ᶠ z in 𝓝 (join q s), Regular B a b (S ∘ base)
      (fun w => fderiv ℝ S (base w) (e (w 2))) z := by
  have hx : ∀ᶠ y in 𝓝 q, S y ∈ B ∧ ContDiffAt ℝ 2 S y ∧ ∀ᶠ u in 𝓝 y, pair a b (S u) = u :=
    (hd.continuousAt.eventually (h.dom.mem_nhds hs)).and
      ((hd.eventually (by decide)).and (eventually_eventually_nhds.mpr he))
  have ht : Tendsto base (𝓝 (join q s)) (𝓝 q) := by
    simpa only [base_join] using (base_diff (join q s)).continuousAt.tendsto
  filter_upwards [ht.eventually hx] with z hz
  obtain ⟨hp,hz,hy⟩ := hz
  constructor
  · exact hp
  · apply Fixed.direction_iff.mpr
    rw [Function.comp_apply,lift_projection h hp hz hy]
    exact hn _
  · exact (hz.differentiableAt (by decide)).comp z (base_diff z)
  · have h₁ : ContDiffAt ℝ 1 (fderiv ℝ S) (base z) := hz.fderiv_right (by norm_num)
    exact ((h₁.differentiableAt one_ne_zero).comp z (base_diff z)).clm_apply
      ((hg (z 2)).comp z (differentiableAt_apply 2 z))

end JetSpace
end Heat.Flows
