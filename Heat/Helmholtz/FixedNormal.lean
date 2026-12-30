module

public import Heat.Helmholtz.SingularPoint

@[expose] public section

/-! A second new eigenvalue requires a moving singular normal. This
criterion is invariant under the swap of the two input modes. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


namespace Singular

open Bivariate


variable {a b c d : Scalar} {μ ν ρ σ : ℝ} {x : Point} {B : Set Point}

lemma wedge_swap (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    wedge b a x = ![wedge a b x 2,wedge a b x 1,wedge a b x 0] := by
  by_cases hr : regular a b x
  · have hs : Submersion a b x := ⟨ha,hb,hr⟩
    have h₁ := hs.mix_first 0 1 1 0
    have h₂ := hs.mix_second 0 1 1 0
    rw [mix_right,mix_left] at h₁ h₂
    rw [wedge,h₁,h₂]
    apply Quadratic.three_coords <;>
      simp [gramAction,wedge,cross_apply] <;> ring
  have hx : ¬ regular b a x := fun hh => hr (regular_swap hh)
  have h₁ : first a b x = 0 := not_not.mp fun h => hr (first_regular h)
  have h₂ : first b a x = 0 := not_not.mp fun h => hx (first_regular h)
  simp [wedge,h₁,h₂]
  funext i
  fin_cases i <;> rfl

lemma reverse_access (ha : AnalyticOnNhd ℝ a B) (hb : AnalyticOnNhd ℝ b B)
    (hr : pairRank B a b = 3) (hz : ∀ y ∈ B, discriminant (wedge a b y) = 0)
    (hw : ¬ ∃ x ∈ B, wedge a b x 0 ≠ 0) :
    (∃ y ∈ B, wedge b a y 0 ≠ 0) ∧
    (∀ y ∈ B, discriminant (wedge b a y) = 0) ∧
    (∀ y ∈ B, wedge b a y 1 = 0*wedge b a y 0) := by
  push Not at hw
  have h₁ (y) (hy : y ∈ B) : wedge a b y 1 = 0 := by
    have he := hz y hy
    simpa [discriminant,hw y hy] using he
  refine ⟨?_,?_,?_⟩
  · obtain ⟨y,hy,he⟩ := (rank_three_data hr).2
    refine ⟨y,hy,?_⟩
    rw [wedge_swap (ha y hy) (hb y hy)]
    change wedge a b y 2 ≠ 0
    intro hh
    apply he
    funext i
    fin_cases i
    · exact hw y hy
    · exact h₁ y hy
    exact hh
  · intro y hy
    simp [wedge_swap (ha y hy) (hb y hy),discriminant,hw y hy,h₁ y hy]
  intro y hy
  simp [wedge_swap (ha y hy) (hb y hy),h₁ y hy]

def FixedNormal (B : Set Point) (a b : Scalar) : Prop :=
  ∃ v : Point, ∀ x ∈ B, ∃ r : ℝ, wedge a b x = r • v

lemma fixed_ratio (hf : FixedNormal B a b) (hw : ∃ x ∈ B, wedge a b x 0 ≠ 0) :
    ∃ r : ℝ, ∀ y ∈ B, wedge a b y 1 = r*wedge a b y 0 := by
  obtain ⟨v,hv⟩ := hf
  obtain ⟨x,hx,hx'⟩ := hw
  obtain ⟨t,ht⟩ := hv x hx
  have hn : v 0 ≠ 0 := fun hh => hx' (by rw [ht,Pi.smul_apply,hh,smul_zero])
  refine ⟨v 1 / v 0,?_⟩
  intro y hy
  obtain ⟨u,hu⟩ := hv y hy
  simp only [hu,Pi.smul_apply,smul_eq_mul,mul_left_comm _ u,div_mul_cancel₀ _ hn]

theorem fixed_spectrum (h : Triple B a b c μ ν ρ)
    (ho : IsOpen B) (hc : IsPreconnected B) (hr : pairRank B a b = 3)
    (hn : ¬ Constant B c) (ha : Active B a c) (hb : Active B b c)
    (hf : FixedNormal B a b) : SimpleSpectrum B a b c μ ν ρ := by
  by_cases hw : ∃ x ∈ B, discriminant (wedge a b x) ≠ 0
  · exact invertible_spectrum h ho hc hr hn hw
  push Not at hw
  by_cases hv : ∃ x ∈ B, wedge a b x 0 ≠ 0
  · obtain ⟨r,he⟩ := fixed_ratio hf hv
    exact fixed_oriented h ho hc hr hn ha hv hw r he
  obtain ⟨hw',hz,he⟩ := reverse_access (Reg.eigen_analytic ho h.first)
    (Reg.eigen_analytic ho h.second) hr hw hv
  have hr' := (pair_swap h ho hc).symm.trans hr
  have ht := fixed_oriented (swapTriple h) ho hc hr' hn hb hw' hz 0 he
  intro σ d
  refine ⟨?_,fun hs => hs.realize h ho⟩
  rintro ⟨hd,hz⟩
  apply Supported.swap
  apply (ht σ d).mp
  refine ⟨hd,fun y hy => ?_⟩
  have ht : tangent b a y = -tangent a b y := (cross_anticomm _ _).symm
  rw [Z,ht,map_neg,show fderiv ℝ d y (tangent a b y) = 0 from hz y hy,neg_zero]

theorem fixed_completion (h : Triple B a b c μ ν ρ) (h' : Triple B a b d μ ν σ)
    (ho : IsOpen B) (hc : IsPreconnected B) (hr : pairRank B a b = 3)
    (hn : ¬ Constant B c) (hn' : ¬ Constant B d) (ha : Active B a c) (hb : Active B b c)
    (hf : FixedNormal B a b) : EquivalentModes B c d ρ σ := by
  exact ((fixed_spectrum h ho hc hr hn ha hb hf σ d).mp
    ⟨h'.third,fun _ hy => basic_third h' ho hy⟩).equivalent hn' h'.distinct.2.1 h'.distinct.2.2

end Singular

end Heat.Helmholtz.Fiber
