module

public import Heat.Helmholtz.FibreChoices

@[expose] public section

/-! Any locally analytic branch of a finite correspondence has regular zeros on a common dense open locus. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
variable {T : Point → Set ℝ} {o : Point} {G : Scalar} {z : ℝ}

lemma live_lower (h : ∀ x, (T x).Finite) (o : Point) :
    ∀ᶠ y in 𝓝 o, (live T o).ncard ≤ (live T y).ncard := by
  obtain ⟨g,_,hg⟩ := live_graph h o
  filter_upwards [hg] with y hy
  exact ncard_le_ncard_of_injOn _ (image_subset_iff.mp hy.2) hy.1 (finite_live h _)

lemma live_upper (h : ∀ x, (T x).Finite) :
    ∀ᶠ o in residual Point, ∀ᶠ y in 𝓝 o, (live T y).ncard ≤ (live T o).ncard := by
  have hh : ∀ᶠ o in residual Point, ∀ n : ℕ, (live T o).ncard ≤ n →
      closure {y | (live T y).ncard ≤ n} ∈ 𝓝 o :=
    eventually_countable_forall.mpr fun n => Invertible.inside {y | (live T y).ncard ≤ n}
  filter_upwards [hh] with x hx
  filter_upwards [hx _ le_rfl] with y hc
  obtain ⟨_,hz,hw⟩ := mem_closure_iff_nhds.mp hc _ (live_lower h y)
  exact le_trans hz hw

def Clear (T : Point → Set ℝ) (o : Point) :=
  ∀ G, branch T o G → G o = 0 → ∀ᶠ y in 𝓝 o, G y = 0

lemma upper_clear (h : ∀ x, (T x).Finite)
    (hu : ∀ᶠ y in 𝓝 o, (live T y).ncard ≤ (live T o).ncard) : Clear T o := by
  intro G hG he
  obtain ⟨g,hg,hv⟩ := live_graph h o
  have hs := finite_live h o
  have ht : ∀ᶠ y in 𝓝 o, ∀ z ∈ live T o, g z y ≠ G y := by
    apply hs.eventually_all.mpr
    intro z hz
    have hn : g z o - G o ≠ 0 := by rw [(hg z hz).1,he,sub_zero];exact hz.1
    filter_upwards [((hg z hz).2.1.sub hG.1).continuousAt.eventually_ne hn] with y hy
    exact sub_ne_zero.mp hy
  filter_upwards [hu,hv,ht,hG.1.eventually_analyticAt,eventually_eventually_nhds.mpr hG.2]
      with y hy hm hn ha hh
  by_contra hz
  have hI : (fun z => g z y) '' live T o = live T y :=
    eq_of_subset_of_ncard_le hm.2 (by rwa [hm.1.ncard_image]) (finite_live h y)
  have hw : G y ∈ live T y := ⟨hz,G,rfl,ha,hh⟩
  rw [←hI] at hw
  obtain ⟨z,hz,he⟩ := hw
  exact hn z hz he

theorem clears (h : ∀ x, (T x).Finite) :
    ∀ᶠ o in residual Point, ∀ᶠ y in 𝓝 o, Clear T y := by
  filter_upwards [live_upper h] with o ho
  filter_upwards [live_lower h o,eventually_eventually_nhds.mpr ho] with y he hy
  exact upper_clear h (hy.mono fun _ hh => hh.trans he)

end Fibre

end Heat.Helmholtz.Rational
