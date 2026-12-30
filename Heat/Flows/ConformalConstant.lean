module

public import Heat.Flows.ConformalCalculus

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

lemma constant_imag {s : Set Point} (hc : IsPreconnected s) (hx : x ∈ s) (f : Point → ℂ)
    (ha : ContinuousOn f s) (hr : ∀ y ∈ s, (f y).re = (f x).re)
    (hm : ∀ y ∈ s, ‖f y‖^2 = ‖f x‖^2) :
    ∀ y ∈ s, f y = f x := by
  have hz (y) (hy : y ∈ s) : (f y).im^2 = (f x).im^2 := by
    have he := hm y hy
    rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply,Complex.normSq_apply,hr _ hy] at he
    simpa only [sq] using add_left_cancel he
  intro y hy
  apply Complex.ext (hr _ hy)
  rcases (sq_eq_sq_iff_eq_or_eq_neg.mp (hz y hy)) with he|he
  · exact he
  have hc' : ContinuousOn (fun z => (f z).im) s := Complex.continuous_im.comp_continuousOn ha
  have hh : (0:ℝ) ∈ (fun z => (f z).im) '' s := by
    rcases le_total (f x).im 0 with h|h
    · exact hc.intermediate_value hx hy hc' ⟨h,by linarith⟩
    exact hc.intermediate_value hy hx hc' ⟨by linarith,h⟩
  obtain ⟨z,hz',hz''⟩ := hh
  change (f z).im = 0 at hz''
  have hv := hz z hz'
  rw [hz'',zero_pow (by decide : 2 ≠ 0)] at hv
  rw [he,sq_eq_zero_iff.mp hv.symm,neg_zero]

lemma constant_plane {s : Set Point} (hc : IsPreconnected s) (hx : x ∈ s)
    (ha : AnalyticAt ℂ j (plane x)) (hd : deriv j (plane x) ≠ 0)
    (hv : ∀ y ∈ s, j (plane y) = j (plane x)) : ∀ y ∈ s, plane y = plane x := by
  let g := ha.hasStrictDerivAt.localInverse _ _ _ hd
  have he : ∀ᶠ z in 𝓝 (plane x), g (j z) = z := ha.hasStrictDerivAt.eventually_left_inverse hd
  obtain ⟨U,hsub,hU,hxU⟩ := mem_nhds_iff.mp he
  have hc' : Continuous plane := continuous_iff_continuousAt.mpr fun _ => (analytic_plane _).continuousAt
  let u := plane ⁻¹' U
  have hu : IsOpen u := hU.preimage hc'
  let v := plane ⁻¹' {plane x}ᶜ
  have ho : IsOpen v := isClosed_singleton.isOpen_compl.preimage hc'
  have hs : s ⊆ u ∪ v := by
    intro y hy
    by_cases hy' : plane y = plane x
    · left
      exact show plane y ∈ U from hy'.symm ▸ hxU
    exact Or.inr hy'
  intro y hy
  by_contra hn
  obtain ⟨z,hz,hzu,hzv⟩ := hc u v hu ho hs ⟨x,hx,hxU⟩ ⟨y,hy,hn⟩
  have hz' : g (j (plane z)) = plane z := hsub hzu
  exact hzv (hz'.symm.trans ((congrArg g (hv z hz)).trans he.self_of_nhds))

end Conformal
end Translation
end Transnormal
end Heat.Flows
