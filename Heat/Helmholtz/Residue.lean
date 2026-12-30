module

public import Heat.Helmholtz.Cramer

@[expose] public section

/-! The putative logarithmic derivative has residue −3.
A single polarized equation forces the second logarithmic quotient
to have at most a simple pole, ruling out that residue. -/

noncomputable section
namespace Heat.Helmholtz.Hol
open Complex Set Filter
open scoped ComplexConjugate
open scoped Topology ContDiff


variable {A B p : ℂ} {u g : ℂ → ℂ}

lemma polar_factor {a x : ℂ} (hx : x ≠ 0) (he : g =ᶠ[𝓝 x] fun z => a-3/z)
    (hu : u x = deriv g x + g x ^ 2) :
    x^2*u x = 12-6*a*x+a^2*x^2 ∧ x^2*g x = a*x^2-3*x := by
  have hd : HasDerivAt (fun z => a - 3/z) (0-(0*x-3*1)/x^2) x :=
    (hasDerivAt_const x a).sub ((hasDerivAt_const x (3:ℂ)).div (hasDerivAt_id' x) hx)
  rw [hu,he.deriv_eq,hd.deriv,he.eq_of_nhds]
  constructor <;> field_simp
  ring

lemma impossible_pole {y v h a : ℂ} (hB : B ≠ 0) (hy : y ≠ 0)
    (hp : p ≠ 0) (hg : g =ᶠ[𝓝 p] fun z => a-3/z)
    (hu : ∀ᶠ z in 𝓝 p, u z = deriv g z + g z ^ 2)
    (he : ∀ᶠ x in 𝓝 p, bilinear A B x y (u x) (g x) v h = 0) : False := by
  let F := fun x => euler A B x y ^ 2*(12-6*a*x+a^2*x^2) +
    slopeG A B y h x * (a*x^2-3*x) - x^2 * rightG A B y v h x
  have ha : AnalyticOnNhd ℂ F univ := by
    intro x _
    unfold F slopeG rightG euler drift
    fun_prop
  have hz : F =ᶠ[𝓝 p] 0 := by
    filter_upwards [he,hu,eventually_eventually_nhds.mpr hg,
      (isOpen_compl_singleton.eventually_mem (show p ∈ ({0}:Set ℂ)ᶜ from hp))] with x hx hu' hg' hx'
    obtain ⟨e,f⟩ := polar_factor hx' hg' hu'
    unfold F
    rw [← e,← f,← row hx]
    simp only [Pi.zero_apply]
    ring
  have e := ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ _) hz (mem_univ 0)
  simp [F,euler,hy,hB] at e

theorem no_diagonal_away (hA : A ≠ 0) (hB : B ≠ 0) (hne : A^2 ≠ B^2)
    (hp : p ≠ 0) (hu : AnalyticAt ℂ u p) (hg : AnalyticAt ℂ g p)
    (hh : ∀ᶠ z in 𝓝 p, u z = deriv g z + g z ^ 2)
    (hd : ∀ᶠ z in 𝓝 p, diagonal A B u g z = 0) : False := by
  have he := polarize_diagonal hu hg hd
  have hpn : conj p ≠ 0 := by simpa using hp
  apply impossible_pole (a:=g p+3/p) hB hpn hp _ hh he.self_of_nhds
  have hx : ∀ᶠ x in 𝓝 p, x ≠ 0 := isOpen_compl_singleton.eventually_mem hp
  filter_upwards [hx,he] with z hz hz'
  have h := forced_residue hA hB hpn (by simpa using hz : conj z ≠ 0)
    (row_det_zero hne hd he.self_of_nhds hz')
  apply eq_sub_iff_add_eq.mpr
  simpa [map_ofNat] using congrArg (fun q : ℂ => conj q) h

theorem no_diagonal (hA : A ≠ 0) (hB : B ≠ 0) (hne : A^2 ≠ B^2)
    (hu : AnalyticAt ℂ u p) (hg : AnalyticAt ℂ g p)
    (hh : ∀ᶠ z in 𝓝 p, u z = deriv g z + g z ^ 2)
    (hd : ∀ᶠ z in 𝓝 p, diagonal A B u g z = 0) : False := by
  by_cases hp : p ≠ 0
  · exact no_diagonal_away hA hB hne hp hu hg hh hd
  push Not at hp
  subst p
  have h := (hu.eventually_analyticAt.and (hg.eventually_analyticAt.and
    ((eventually_eventually_nhds.mpr hh).and (eventually_eventually_nhds.mpr hd)))).filter_mono
      (nhdsWithin_le_nhds (s:=({0}:Set ℂ)ᶜ))
  obtain ⟨p,hp,ha,hb,hc,hd'⟩ := ((show ∀ᶠ x in 𝓝[≠] (0:ℂ), x ≠ 0 from self_mem_nhdsWithin).and h).exists
  exact no_diagonal_away hA hB hne hp ha hb hc hd'

end Heat.Helmholtz.Hol
