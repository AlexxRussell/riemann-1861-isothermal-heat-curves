module

public import Heat.Helmholtz.LinearLabels

@[expose] public section

/-! The three fixed label choices cover the entire nonproportional
rank-two locus, even if both diagonal entries of the first variation vanish. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


variable {a b : Scalar} {x : Point} {r s u v : ℝ}

lemma Submersion.line_mixed (h : Submersion a b x)
    (hv : variation a b x ≠ 0) (hw : ∀ᶠ y in 𝓝 x, wedge a b y = 0)
    (hn : r*v-s*u ≠ 0) (he : gramAction r s u v (first a b x) 2 ≠ 0) :
    RegularLine (mix a b r s) (mix a b u v) x := by
  refine ⟨h.mixed hn,?_,h.mix_variation hn hv,?_⟩
  · rw [h.mix_first,Pi.smul_apply,smul_eq_mul]
    exact mul_ne_zero hn he
  filter_upwards [h.near,hw,(anaFirst h.aa h.ab).continuousAt.eventually_ne
    (variation_regular hv)] with y hy hyw hyf
  exact hy.mix_wedge _ _ _ _ hyf hyw

lemma mix_left (a b : Scalar) : mix a b 1 0 = a := by funext y; simp [mix]
lemma mix_right (a b : Scalar) : mix a b 0 1 = b := by funext y; simp [mix]
lemma mix_sum (a b : Scalar) : mix a b 1 1 = a+b := by funext y; simp [mix]

theorem line_choice (h : Submersion a b x)
    (hv : variation a b x ≠ 0) (hw : ∀ᶠ y in 𝓝 x, wedge a b y = 0) :
    RegularLine a b x ∨ RegularLine b a x ∨ RegularLine a (a+b) x := by
  by_cases h₂ : first a b x 2 ≠ 0
  · exact .inl ⟨h,h₂,hv,hw⟩
  right
  by_cases h₀ : first a b x 0 ≠ 0
  · left
    have hv' := h.line_mixed hv hw (r:=0) (s:=1) (u:=1) (v:=0) (by norm_num)
      (by simpa [gramAction])
    rw [mix_right,mix_left] at hv'
    exact hv'
  right
  have h₁ : first a b x 1 ≠ 0 := by
    push Not at h₀ h₂
    intro he
    apply variation_regular hv
    funext i
    fin_cases i <;> assumption
  have hv' := h.line_mixed hv hw (r:=1) (s:=0) (u:=1) (v:=1) (by norm_num)
    (by simp [gramAction,not_not.mp h₀,not_not.mp h₂,h₁])
  rw [mix_left,mix_sum] at hv'
  exact hv'

lemma pair_rank_two {B : Set Point} (h : pairRank B a b = 2) : ∀ y ∈ B, wedge a b y = 0 := by
  apply zero_on
  intro hw
  unfold pairRank at h
  rw [ite_eq_right (show ¬ HasNonzero B (volume a b) from fun hv => by simp [hv] at h),ite_eq_left hw] at h
  contradiction

theorem generic_choice {B : Set Point} {μ ν : ℝ} (ho : IsOpen B)
    (hc : IsPreconnected B) (ha : EigenOn B a μ) (hb : EigenOn B b ν)
    (hd : μ ≠ ν) (hr : pairRank B a b = 2) :
    Generic B (fun x => RegularLine a b x ∨ RegularLine b a x ∨ RegularLine a (a+b) x) := by
  apply (generic_variation ho hc ha hb hd (by omega)).imp
  intro x hx hv
  exact line_choice ⟨Reg.eigen_analytic ho ha x hx,Reg.eigen_analytic ho hb x hx,
    first_regular (variation_regular hv)⟩ hv ((ho.eventually_mem hx).mono (pair_rank_two hr))

end Heat.Helmholtz.Fiber
