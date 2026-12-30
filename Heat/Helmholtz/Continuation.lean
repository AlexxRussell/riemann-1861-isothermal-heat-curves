module

public import Heat.Helmholtz.Arc

@[expose] public section

/-! Continuation of scalar identities on an entire regular component of a fibre.
Only points on that component need be regular. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

structure RegularArc (a b : Scalar) (B : Set Point) (p : Point) : Prop where
  openDomain : IsOpen B
  base : p ∈ B
  left : AnalyticOnNhd ℝ a B
  right : AnalyticOnNhd ℝ b B
  reg : ∀ y ∈ arc a b B p, regular a b y

namespace RegularArc

variable {a b f : Scalar} {B : Set Point} {p x : Point}
    (H : RegularArc a b B p)

include H

lemma at_left (hx : x ∈ arc a b B p) : AnalyticAt ℝ a x := H.left _ (on_arc hx).1

lemma at_right (hx : x ∈ arc a b B p) : AnalyticAt ℝ b x := H.right _ (on_arc hx).1

lemma parameter (hx : x ∈ arc a b B p) :
    ∃ (i : Fin 3) (γ : ℝ → Point), γ (x i) = x ∧ AnalyticAt ℝ γ (x i) ∧
      (∀ᶠ t in 𝓝 (x i), γ t ∈ arc a b B p) ∧
      ∀ᶠ y in 𝓝[arc a b B p] x, γ (y i) = y :=
  parametrise H.openDomain hx (H.at_left hx) (H.at_right hx) (H.reg x hx)

lemma continue_eq {r : ℝ} (hf : AnalyticOnNhd ℝ f (arc a b B p))
    (hx : x ∈ arc a b B p) (he : ∀ᶠ y in 𝓝[arc a b B p] x, f y = r) :
    ∀ y ∈ arc a b B p, f y = r := by
  let S := arc a b B p
  let P (x : Point) := ∀ᶠ y in 𝓝[S] x, f y = r
  have step (z : Point) (hz : z ∈ S) : ∀ᶠ w in 𝓝[S] z, P z ↔ P w := by
    by_cases h : P z
    · exact (eventually_eventually_nhdsWithin.mpr h).mono fun _ hw => iff_of_true h hw
    obtain ⟨i,γ,_,hd,hm,hi⟩ := H.parameter hz
    obtain ⟨l,u,hlu,hu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (hm.and hd.eventually_analyticAt)
    have hj : ∀ᶠ w in 𝓝 z, w i ∈ Ioo l u :=
      (continuous_apply i).continuousAt (isOpen_Ioo.mem_nhds hlu)
    have hc : AnalyticOnNhd ℝ (f ∘ γ) (Ioo l u) := fun t ht =>
      (hf _ (hu ht).1).comp (hu ht).2
    filter_upwards [hi, eventually_nhdsWithin_of_eventually_nhds hj] with w hw hw'
    refine iff_of_false h fun hw₀ => h ?_
    have ev : f ∘ γ =ᶠ[𝓝 (w i)] fun _ => r := by
      have hh : ContinuousAt γ (w i) := (hu hw').2.continuousAt
      have hh' := eventually_nhdsWithin_iff.mp hw₀
      rw [← hw] at hh'
      filter_upwards [hh.eventually hh',isOpen_Ioo.mem_nhds hw'] with t ht ht'
      exact ht (hu ht').1
    have e := hc.eqOn_of_preconnected_of_eventuallyEq
      (show AnalyticOnNhd ℝ (fun _ => r) (Ioo l u) from fun _ _ => analyticAt_const)
      isPreconnected_Ioo hw' ev
    filter_upwards [hi, eventually_nhdsWithin_of_eventually_nhds hj] with v hv hv'
    exact (congrArg f hv.symm).trans (e hv')
  intro y hy
  exact (eventually_nhdsWithin_iff.mp
    (propagate isPreconnected_connectedComponentIn step hx he y hy)).self_of_nhds hy

lemma arc_tangent {γ : ℝ → Point} {t : ℝ} (hγ : AnalyticAt ℝ γ t)
    (hg : ∀ᶠ s in 𝓝 t, γ s ∈ arc a b B p) :
    ∃ r : ℝ, deriv γ t = r • tangent a b (γ t) := by
  have hm := hg.self_of_nhds
  have aux {c : Scalar} (hc : AnalyticAt ℝ c (γ t))
      (he : ∀ y ∈ arc a b B p, c y = c p) : gradient c (γ t) ⬝ᵥ deriv γ t = 0 := by
    rw [← derivative_dot hc.differentiableAt]
    have hd := hc.differentiableAt.hasFDerivAt.comp_hasDerivAt t
      hγ.differentiableAt.hasDerivAt
    exact hd.unique ((hasDerivAt_const t (c p)).congr_of_eventuallyEq
      (hg.mono fun _ h => he _ h))
  apply parallel _ (H.reg _ hm)
  rw [cross_cross_eq_smul_sub_smul,aux (H.at_left hm) (fun _ h => (on_arc h).2.1),
    aux (H.at_right hm) (fun _ h => (on_arc h).2.2),zero_smul,zero_smul,sub_zero]

lemma local_constant (hx : x ∈ arc a b B p)
    (h : ∀ᶠ y in 𝓝[arc a b B p] x, AnalyticAt ℝ f y ∧ Z a b f y = 0) :
    ∀ᶠ y in 𝓝[arc a b B p] x, f y = f x := by
  obtain ⟨i,γ,hx',hd,hm,hi⟩ := H.parameter hx
  have hh := eventually_nhdsWithin_iff.mp h
  rw [← hx'] at hh
  have hs := hm.and (hd.eventually_analyticAt.and (hd.continuousAt.eventually hh))
  obtain ⟨l,u,hlu,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hs
  have dh (t) (ht : t ∈ Ioo l u) : HasDerivAt (f ∘ γ) 0 t := by
    have ha := (hI ht).2.1
    obtain ⟨hf,hz⟩ := (hI ht).2.2 (hI ht).1
    obtain ⟨r,hr⟩ := H.arc_tangent ha
      ((show ∀ᶠ s in 𝓝 t, s ∈ Ioo l u from isOpen_Ioo.mem_nhds ht).mono fun _ h => (hI h).1)
    have dg := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt t ha.differentiableAt.hasDerivAt
    unfold Z at hz
    rwa [hr, map_smul, hz, smul_zero] at dg
  have hj : ∀ᶠ w in 𝓝 x, w i ∈ Ioo l u :=
    (continuous_apply i).continuousAt (isOpen_Ioo.mem_nhds hlu)
  filter_upwards [hi, eventually_nhdsWithin_of_eventually_nhds hj] with y hy hy'
  have hh' := constant_on_interval isOpen_Ioo isPreconnected_Ioo dh _ hy' _ hlu
  simpa only [Function.comp_def, hy, hx'] using hh'

lemma constant (hf : AnalyticOnNhd ℝ f (arc a b B p))
    (hz : ∀ y ∈ arc a b B p, Z a b f y = 0) :
    ∀ y ∈ arc a b B p, f y = f p :=
  H.continue_eq hf (mem_arc a b H.base) (H.local_constant (mem_arc a b H.base)
    (eventually_nhdsWithin_of_forall fun y hy => ⟨hf y hy, hz y hy⟩))

end RegularArc

end Heat.Helmholtz
