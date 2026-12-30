module

public import Heat.Helmholtz.LineCompare
public import Heat.Helmholtz.RankTwoAtlas

@[expose] public section

/-! A third jet along one line fixes the entire ordered triple on a connected domain. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


open Fiber (Scaled Submersion triple_basic)

variable {p u v t : Point} {q μ ν ρ : ℝ} {a b c d e f m l : Scalar}
  {B : Set Point} {F : Labels → ℝ}

def Determines (B : Set Point) (a b c : Scalar) (μ ν ρ : ℝ) (p t : Point) :=
  ∀ d e f, Triple B d e f μ ν ρ →
    (∀ᶠ r in 𝓝 (0:ℝ), Agree 3 a b c d e f (ray p t r)) →
    EqOn d a B ∧ EqOn e b B ∧ EqOn f c B

lemma continue_jet (ha : AnalyticOnNhd ℝ a B) (hd : AnalyticOnNhd ℝ d B)
    (hc : IsPreconnected B) (hx : p ∈ B) (h : ∀ n, Jet (n+3) d a p) : EqOn d a B := by
  have hh : Null.atPoint (hd p hx) - Null.atPoint (ha p hx) = 0 := by
    apply separated
    intro n
    exact restrict ((jet_iff (hd p hx) (ha p hx)).mp (h n)) (by omega)
  exact hd.eqOn_of_preconnected_of_eventuallyEq ha hc hx ((eq_iff _ _).mp (sub_eq_zero.mp hh))

theorem uniqueness (h : Scaled u v t q) (ho : IsOpen B) (hc : IsPreconnected B) (hx : p ∈ B)
    (hg : Chart a b c m l u v p) (ht : Triple B a b c μ ν ρ) :
    Determines B a b c μ ν ρ p t := by
  intro d e f hs hj
  have hh (n : ℕ) : Agree (n+3) a b c d e f p := by
    simpa only [ray_zero] using (prolong_line h ho hx hg ht hs hj n).self_of_nhds
  exact ⟨continue_jet (Reg.eigen_analytic ho ht.first) (Reg.eigen_analytic ho hs.first)
      hc hx (fun n => (hh n).1),
    continue_jet (Reg.eigen_analytic ho ht.second) (Reg.eigen_analytic ho hs.second)
      hc hx (fun n => (hh n).2.1),
    continue_jet (Reg.eigen_analytic ho ht.third) (Reg.eigen_analytic ho hs.third)
      hc hx (fun n => (hh n).2.2)⟩

theorem graph_uniqueness (ho : IsOpen B) (hc : IsPreconnected B) (hx : p ∈ B)
    (ht : Triple B a b c μ ν ρ) (hf : AnalyticAt ℝ F (pair a b p))
    (hg : c =ᶠ[𝓝 p] F ∘ pair a b) (hn : Symbol.IsNull u v)
    (hv : Symbol.offHorizontal a b p u v) (hd : Symbol.pF u v a b F p ≠ 0) :
    Determines B a b c μ ν ρ p (normal u v) :=
  uniqueness (frame hn) ho hc hx (of_graph (Reg.eigen_analytic ho ht.first _ hx)
    (Reg.eigen_analytic ho ht.second _ hx) hf hg hv hd) ht

def Menu (B : Set Point) (a b c : Scalar) (μ ν ρ : ℝ) (x : Point) :=
  ∃ u ∈ Symbol.menu a b x, ∃ k : ℝ, k ≠ 0 ∧
    normal u (k • tangent a b x) ⬝ᵥ normal u (k • tangent a b x) = 1 ∧
    Determines B a b c μ ν ρ x (normal u (k • tangent a b x))

theorem generic_line (ho : IsOpen B) (hc : IsPreconnected B)
    (ht : Triple B a b c μ ν ρ) (hr : RankCase B a b c 3) :
    Generic B (fun x => ∃ F : Labels → ℝ, AnalyticAt ℝ F (pair a b x) ∧
      c =ᶠ[𝓝 x] F ∘ pair a b ∧
      (Symbol.Changing F (pair a b x) → Menu B a b c μ ν ρ x)) := by
  apply ((Symbol.deviation_nonzero ho hc ht hr).and (Symbol.generic_detection ho hc ht hr)).imp
  rintro x hx ⟨he,hh⟩
  have h₀ : Submersion a b x := ⟨Reg.eigen_analytic ho ht.first _ hx,
    Reg.eigen_analytic ho ht.second _ hx,Symbol.deviation_ne_regular he⟩
  obtain ⟨F,hF,hf⟩ := h₀.factor (triple_basic ht ho hx h₀.reg)
  refine ⟨F,hF,hf,fun h => ?_⟩
  obtain ⟨u,hu,k,hk,hn,hv,hd⟩ := hh F hF h
  exact ⟨u,hu,k,hk,(frame hn).vv,graph_uniqueness ho hc hx ht hF hf hn hv hd⟩

end Heat.Helmholtz.Line
