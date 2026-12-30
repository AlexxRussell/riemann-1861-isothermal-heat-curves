module

public import Heat.Helmholtz.ThreeModes
public import Heat.Helmholtz.ConeSpectrum

@[expose] public section

/-! The cone realizes sharpness in the moving singular case. Its normalized
normal cannot be fixed, even locally on any nonempty open patch. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Cone

open Weighted

variable {B : Set Point} {x : Point} {f g : ℝ → ℝ} {σ : ℝ}


theorem sharp (ho : IsOpen B) (hc : IsPreconnected B) (hB : B ⊆ upper) (hn : B.Nonempty) :
    pairRank B H (mode exp) = 3 ∧ ¬ Singular.FixedNormal B H (mode exp) ∧
    (∀ y ∈ B, Bivariate.discriminant (wedge H (mode exp) y) = 0) ∧
    ∀ σ, ∃ v w, Fundamental B σ v w := by
  have hr := intrinsically_three ho hc hB hn
  obtain ⟨c,h,hc'⟩ := triple_exists ho hc hB hn one_ne_zero (by norm_num)
  obtain ⟨d,h',hd'⟩ := triple_exists ho hc hB hn
    (show (3:ℝ) ≠ 0 by norm_num) (by norm_num)
  have he : ¬ EquivalentModes B c d 1 3 := fun hh => (by norm_num : (1:ℝ) ≠ 3) hh.1
  refine ⟨hr,?_,?_,fundamental ho hc hB hn⟩
  · intro hf
    obtain ⟨x,hx,hx'⟩ := hc'.2.1.2.2
    exact he (Singular.fixed_completion h h' ho hc hr hc'.1.2.2 hd'.1.2.2
      ⟨x,hx,regular_swap hx'⟩ hc'.2.1.2.1 hf)
  intro y hy
  by_contra hh
  exact he (unique_third h h' ho hc hr hc'.1.2.2 hd'.1.2.2 ⟨y,hy,hh⟩)

end Cone

end Heat.Helmholtz.Fiber
