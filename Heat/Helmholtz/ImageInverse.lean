module

public import Heat.Helmholtz.SheetGram
public import Heat.Helmholtz.AlongArc
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

@[expose] public section

/-! Local holomorphic inverse branches transfer a whole neighborhood of
regular points to the image plane. No global inverse is assumed. -/

noncomputable section
namespace Heat.Helmholtz.Hol
open Complex Set Filter
open scoped ComplexConjugate
open scoped Topology ContDiff


open Flows Matrix

variable {h l : ℂ → ℂ} {w z : ℂ} {B : Set Point} {c : ℝ}

def LocalBranch (h l : ℂ → ℂ) (z : ℂ) : Prop :=
  AnalyticAt ℂ l z ∧ AnalyticAt ℂ h (l z) ∧ h (l z) = z ∧
  deriv l z * deriv h (l z) = 1

lemma inverse_branch (ha : AnalyticAt ℂ h w) (hn : deriv h w ≠ 0) :
    ∃ l : ℂ → ℂ, l (h w) = w ∧ ∀ᶠ z in 𝓝 (h w), LocalBranch h l z := by
  let l := ha.hasStrictDerivAt.localInverse h _ w hn
  have hl : ∀ᶠ x in 𝓝 w, l (h x) = x := ha.hasStrictDerivAt.eventually_left_inverse hn
  have hm := ha.hasStrictDerivAt.map_nhds_eq hn
  have hi : ∀ᶠ z in 𝓝 (h w), HasDerivAt l (deriv h (l z))⁻¹ z ∧
      AnalyticAt ℂ h (l z) ∧ h (l z) = z ∧ deriv h (l z) ≠ 0 := by
    rw [← hm,eventually_map]
    filter_upwards [ha.eventually_analyticAt,ha.deriv.continuousAt.eventually_ne hn,
      eventually_eventually_nhds.mpr hl] with x hx hn' hy
    rw [hy.self_of_nhds]
    exact ⟨(hx.hasStrictDerivAt.to_local_left_inverse hn' hy).hasDerivAt,hx,rfl,hn'⟩
  refine ⟨l,hl.self_of_nhds,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hi] with z hz
  obtain ⟨hd,hx,hy,hz'⟩ := hz.self_of_nhds
  refine ⟨analyticAt_iff_eventually_differentiableAt.mpr
    (hz.mono fun _ hh => hh.1.differentiableAt),hx,hy,?_⟩
  rw [hd.deriv,inv_mul_cancel₀ hz']

lemma LocalBranch.nonzero (hb : LocalBranch h l z) : deriv l z ≠ 0 := by
  intro he
  exact (show (0:ℂ) ≠ 1 from zero_ne_one) (by rw [← hb.2.2.2,he,zero_mul])

lemma LocalBranch.reciprocal (hb : LocalBranch h l z) :
    normSq (deriv h (l z)) = 1 / normSq (deriv l z) := by
  have hn : normSq (deriv l z) ≠ 0 := by simpa using hb.nonzero
  rw [eq_div_iff hn,mul_comm,← map_mul,hb.2.2.2,map_one]

lemma point_cont {E : Type} [TopologicalSpace E] {z : E} {q : E → ℂ} {f : E → ℝ}
    (hq : ContinuousAt q z) (hf : ContinuousAt f z) :
    ContinuousAt (fun y => point (q y) (f y)) z := by
  rw [continuousAt_pi]
  intro i
  fin_cases i
  · exact continuous_re.continuousAt.comp hq
  · exact continuous_im.continuousAt.comp hq
  exact hf

end Heat.Helmholtz.Hol
