module

public import Heat.Helmholtz.Dense

@[expose] public section

/-! A rank-four witness forces the remaining mode to be constant on the entire
connected domain. No global choice of independent labels is needed. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {B : Set Point} {a b c : Scalar} {p : Point} {μ₁ μ₂ μ₃ : ℝ}

def Constant (B : Set Point) (f : Scalar) : Prop := ∃ k : ℝ, ∀ x ∈ B, f x = k

def Varying (B : Set Point) (a b c : Scalar) : Prop :=
  ¬ Constant B a ∧ ¬ Constant B b ∧ ¬ Constant B c

lemma constant_of_volume (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hp : p ∈ B) (hv : volume a b p ≠ 0) :
    ∃ k : ℝ, (∀ x ∈ B, c x = k) ∧ μ₃ * k = 0 := by
  have ha := Reg.eigen_analytic ho h.first
  have hb := Reg.eigen_analytic ho h.second
  have hr := first_regular (wedge_first (volume_wedge hv))
  obtain ⟨F,hF,he⟩ := third_profile h ho hp hr
  have hn := (anaVolume (ha p hp) (hb p hp)).continuousAt.eventually_ne hv
  have hd := (pair_continuous (ha p hp).continuousAt (hb p hp).continuousAt).eventually
    (hF.eventually (by decide))
  obtain ⟨U,hu,hk,hp',hs⟩ := neighborhood_ball ((ho.eventually_mem hp).and (hn.and (hd.and he)))
  have hU : U ⊆ B := fun x hx => (hs x hx).1
  have hh (x) (hx : x ∈ U) : arcRank a b U x = 4 :=
    four_of_volume hu (ha.mono hU) (hb.mono hU) (mem_arc a b hx) (hs x hx).2.1
  obtain ⟨k,hk',hm⟩ := third_constant_of_four (F := F) (restrictTriple h hU) hu hk hp' hr
    (fun x hx => (hs x hx).2.2.1) (fun x hx => (hs x hx).2.2.2)
    (fun x hx => subset_closure ⟨hx,hh x hx⟩)
  have e : c =ᶠ[𝓝 p] (fun _ => k) := (hu.eventually_mem hp').mono hk'
  have eq := (Reg.eigen_analytic ho h.third).eqOn_of_preconnected_of_eventuallyEq
    (show AnalyticOnNhd ℝ (fun _ => k) B from fun _ _ => analyticAt_const) hc hp e
  exact ⟨k, fun _ hx => eq hx, hm⟩

theorem bound_by_three (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hn : ¬ Constant B c) : pairRank B a b ≤ 3 := by
  have hv : ¬ HasNonzero B (volume a b) := by
    rintro ⟨x,hx,hv⟩
    obtain ⟨k,hk,_⟩ := constant_of_volume h ho hc hx hv
    exact hn ⟨k,hk⟩
  rw [pairRank,ite_eq_right hv]
  split_ifs <;> decide

theorem constant_mode (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hn : B.Nonempty) (hc : Constant B c) :
    (∃ k : ℝ, (∀ x ∈ B, c x = k) ∧ μ₃ * k = 0) ∧ ∀ x ∈ B, regular a b x := by
  obtain ⟨k,hk⟩ := hc
  have he (x) (hx : x ∈ B) : c =ᶠ[𝓝 x] (fun _ => k) := (ho.eventually_mem hx).mono hk
  obtain ⟨p,hp⟩ := hn
  refine ⟨⟨k,hk,?_⟩,?_⟩
  · rw [← hk p hp, ← h.third.2 p hp, lap_congr (he p hp)]
    simp [laplacian,coordinate]
  intro x hx
  apply regular_of_dependence (h.rank x hx) (r := 0) (s := 0)
  rw [grad_congr (he x hx)]
  funext i
  simp [gradient,coordinate]

end Heat.Helmholtz
