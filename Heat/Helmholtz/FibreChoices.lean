module

public import Heat.Helmholtz.FibreAtlas

@[expose] public section

/-! Distinct nonzero values of analytic sections of a finite correspondence persist locally. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
open Realize (Compatible ringAt)
open Ray (data data_succ readings keep_known)
variable {Ω : Type*} {I J : Type} {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {f g : Batch p} {n m : ℕ} {l : Fin 3}

variable {T : Point → Set ℝ} {o : Point} {G : Scalar} {z : ℝ}

def branch (T : Point → Set ℝ) (o : Point) (G : Scalar) :=
  AnalyticAt ℝ G o ∧ ∀ᶠ y in 𝓝 o, G y ∈ T y

def live (T : Point → Set ℝ) (o : Point) :=
  {z | z ≠ 0 ∧ ∃ G, G o = z ∧ branch T o G}

lemma finite_live (h : ∀ x, (T x).Finite) (o : Point) : (live T o).Finite := by
  apply (h o).subset
  rintro _ ⟨_,G,rfl,hG⟩
  exact hG.2.self_of_nhds

lemma branch.near (h : branch T o G) (hn : G o ≠ 0) :
    ∀ᶠ y in 𝓝 o, G y ∈ live T y := by
  filter_upwards [h.1.eventually_analyticAt,eventually_eventually_nhds.mpr h.2,
    h.1.continuousAt.eventually_ne hn] with y ha hb hc
  exact ⟨hc,G,rfl,ha,hb⟩

lemma branch.inject {S : Set ℝ} (hs : S.Finite) {g : ℝ → Scalar}
    (he : ∀ z ∈ S, g z o = z) (ha : ∀ z ∈ S, branch T o (g z)) :
    ∀ᶠ y in 𝓝 o, InjOn (fun z => g z y) S := by
  suffices ∀ᶠ y in 𝓝 o, ∀ z ∈ S, ∀ w ∈ S, g z y = g w y → z = w from
    this.mono fun _ hy _ hz _ hw => hy _ hz _ hw
  apply hs.eventually_all.mpr
  intro z hz
  apply hs.eventually_all.mpr
  intro w hw
  by_cases h : z = w
  · exact Eventually.of_forall (fun _ _ => h)
  have hn : g z o - g w o ≠ 0 := by rw [he _ hz,he _ hw]; exact sub_ne_zero.mpr h
  filter_upwards [((ha z hz).1.sub (ha w hw).1).continuousAt.eventually_ne hn] with y hy h
  exact (hy (sub_eq_zero.mpr h)).elim

lemma live_graph (h : ∀ x, (T x).Finite) (o : Point) :
    ∃ g : ℝ → Scalar, (∀ z ∈ live T o, g z o = z ∧ branch T o (g z)) ∧
      ∀ᶠ y in 𝓝 o, InjOn (fun z => g z y) (live T o) ∧
        (fun z => g z y) '' live T o ⊆ live T y := by
  choose! g he hg using (fun z (hz : z ∈ live T o) => hz.2)
  have hs := finite_live h o
  refine ⟨g,fun z hz => ⟨he z hz,hg z hz⟩,?_⟩
  have ht := hs.eventually_all.mpr (fun z hz => (hg z hz).near (by rw [he z hz];exact hz.1))
  filter_upwards [branch.inject hs he hg,ht] with y hy hr
  exact ⟨hy,image_subset_iff.mpr hr⟩

end Fibre

end Heat.Helmholtz.Rational
