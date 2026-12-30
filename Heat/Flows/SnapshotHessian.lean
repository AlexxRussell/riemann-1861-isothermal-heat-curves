module

public import Heat.Flows.BivariateHessian
public import Heat.Flows.LineChart

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}


open Bivariate
variable {t s : ℝ} {F G : Labels → ℝ} {w : Scalar}

/-- In the affine span of Gram matrices, the two independent tangent
derivatives pick out a Hessian direction. The middle component is twice
the mixed derivative. -/
def obstruction (f g : Scalar) (x : Point) := discriminant (wedge f g x)

lemma obstruction_ne {y : Point} (hn : obstruction f g y ≠ 0) : wedge f g y ≠ 0 := by
  intro hh
  exact hn (by simp [obstruction,discriminant,hh])

lemma obstruction_cont (hf : AnalyticAt ℝ f p) (hg : AnalyticAt ℝ g p) :
    ContinuousAt (obstruction f g) p := by
  have h i := (anaCoord (anaWedge hf hg) i).continuousAt
  exact ((continuousAt_const.mul (h 0)).mul (h 2)).sub ((h 1).pow 2)

lemma System.nearby (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hr : regular (u t) (u s) p) (hp : p ∈ B) :
    ∀ᶠ x in 𝓝 p, x ∈ B ∧ regular (u t) (u s) x :=
  (h.dom.eventually_mem hp).and
    ((anaTangent (h.analytic t ht p hp) (h.analytic s hs p hp)).continuousAt.eventually_ne
      (show Heat.Helmholtz.tangent (u t) (u s) p ≠ 0 from hr))

lemma System.profile (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hp : p ∈ B) (hr : regular (u t) (u s) p) (hc : Space B a b c) :
    ∃ F : Labels → ℝ, AnalyticAt ℝ F (pair (u t) (u s) p) ∧
      c =ᶠ[𝓝 p] F ∘ pair (u t) (u s) := by
  obtain ⟨U,ho,_,hm,hh⟩ := neighborhood_ball (h.nearby ht hs hr hp)
  exact analytic_factor ho hm (h.analytic t ht p hp) (h.analytic s hs p hp) hr (hc.1 p hp)
    (h.basic_change ht hs (fun _ hx => (hh _ hx).1) (fun _ hx => (hh _ hx).2) hc.2.1)

lemma System.hessian_axis (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hp : p ∈ B) (hn : wedge (u t) (u s) p ≠ 0)
    (hc : Space B a b c) (hF : AnalyticAt ℝ F (pair (u t) (u s) p))
    (he : c =ᶠ[𝓝 p] F ∘ pair (u t) (u s)) :
    ∃ d : ℝ, normal F (pair (u t) (u s) p) = d • wedge (u t) (u s) p := by
  have hr := first_regular (wedge_first hn)
  obtain ⟨U,ho,_,hm,hh⟩ := neighborhood_ball ((h.nearby ht hs hr hp).and he)
  have hsub : U ⊆ B := fun _ hx => (hh _ hx).1.1
  have hr' (x) (hx : x ∈ U) := (hh x hx).1.2
  have hl := h.basic_change ht hs hsub hr' hc.2.2
  have hd := h.basic_change ht hs hsub hr' (h.basic_drift ht hs)
  have eq : EqOn c (F ∘ pair (u t) (u s)) U := fun _ hx => (hh _ hx).2
  let q := pair (u t) (u s) p
  have hz : ∀ y ∈ arc (u t) (u s) U p,
      normal F q ⬝ᵥ gram (u t) (u s) y = laplacian c p - fderiv ℝ F q (drift (u t) (u s) p) := by
    intro y hy
    have hy' := (on_arc hy).1
    have hq : pair (u t) (u s) y = q := pair_eq_iff.mpr (on_arc hy).2
    have ha : AnalyticAt ℝ F (pair (u t) (u s) y) := hq.symm ▸ hF
    have hx := mem_arc (u t) (u s) hm
    have H := lap_congr (eq.eventuallyEq_of_mem (ho.mem_nhds hy'))
    rw [lap_chain (h.smooth ht y (hsub hy')) (h.smooth hs y (hsub hy')) ha.contDiffAt,
      hq,hd p hm y hy p hx,hl p hm y hy p hx] at H
    exact eq_sub_of_add_eq H.symm
  obtain ⟨h₁,h₂,_⟩ := normal_jets ho ((h.analytic t ht).mono hsub)
    ((h.analytic s hs).mono hsub) hz (mem_arc _ _ hm)
  apply parallel _ hn
  rw [wedge,cross_cross_eq_smul_sub_smul,dotProduct_comm _ (normal F q),
    dotProduct_comm _ (normal F q),h₁,h₂,zero_smul,zero_smul,sub_self]


/-- A nonlinear member of the spatial space has invertible profile
Hessian somewhere whenever the jet obstruction is nonzero somewhere. -/
lemma System.nonlinear_mark (h : System B I a b u) (ht : t ∈ I) (hs : s ∈ I)
    (hp : p ∈ B) (hn : obstruction (u t) (u s) p ≠ 0)
    (hc : Space B a b c) (ha : ¬ AffineSpace B (u t) (u s) c) :
    ∃ x ∈ B, obstruction (u t) (u s) x ≠ 0 ∧ ∃ F : Labels → ℝ,
      AnalyticAt ℝ F (pair (u t) (u s) x) ∧ c =ᶠ[𝓝 x] F ∘ pair (u t) (u s) ∧
      discriminant (normal F (pair (u t) (u s) x)) ≠ 0 := by
  have hf := h.analytic t ht
  have hg := h.analytic s hs
  have hr := first_regular (wedge_first (obstruction_ne hn))
  obtain ⟨F,hF,he⟩ := h.profile ht hs hp hr hc
  have hh := (pair_continuous (hf _ hp).continuousAt (hg _ hp).continuousAt).eventually
    hF.eventually_analyticAt
  have ho := (obstruction_cont (hf _ hp) (hg _ hp)).eventually_ne hn
  by_contra hnone
  apply ha
  have hz : ∀ᶠ y in 𝓝 (pair (u t) (u s) p), normal F y = 0 := by
    apply recover_identity (hf _ hp) (hg _ hp) hr
    filter_upwards [h.dom.eventually_mem hp,ho,hh,eventually_eventually_nhds.mpr he]
      with x hx hx' hfx he'
    obtain ⟨d,hd⟩ := h.hessian_axis ht hs hx (obstruction_ne hx') hc hfx he'
    by_cases h₀ : d = 0
    · rw [hd,h₀,zero_smul]
    exfalso
    apply hnone
    refine ⟨x,hx,hx',F,hfx,he',?_⟩
    rw [hd,discriminant_smul]
    exact mul_ne_zero (pow_ne_zero _ h₀) hx'
  obtain ⟨r,v,d,hg'⟩ := Bivariate.flat hF hz
  have ha' : AnalyticOnNhd ℝ (fun y => r*u t y + v*u s y + d) B :=
    fun _ hy => ((analyticAt_const.mul (hf _ hy)).add
      (analyticAt_const.mul (hg _ hy))).add analyticAt_const
  have he' : c =ᶠ[𝓝 p] fun y => r*u t y + v*u s y + d := he.trans
    ((pair_continuous (hf _ hp).continuousAt (hg _ hp).continuousAt).eventually hg')
  exact ⟨r,v,d,fun _ hx => hc.1.eqOn_of_preconnected_of_eventuallyEq ha' h.conn hp he' hx⟩

end Snapshot
end Heat.Flows
