module

public import Heat.Helmholtz.Directional
public import Heat.Flows.Submersion
public import Heat.Flows.Isotropic

@[expose] public section

/-! Connected components of level sets, with local real analytic coordinates.
All neighbourhood statements on arcs are relative to the actual component. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

variable {a b c : Scalar} {B : Set Point} {p x y : Point}

abbrev arc (a b : Scalar) (B : Set Point) (p : Point) :=
  connectedComponentIn (fibre a b B p) p

lemma mem_arc (a b : Scalar) (hp : p ∈ B) : p ∈ arc a b B p :=
  mem_connectedComponentIn (self_mem_fibre hp _ _)

lemma on_arc (hx : x ∈ arc a b B p) : x ∈ B ∧ a x = a p ∧ b x = b p :=
  connectedComponentIn_subset _ _ hx

lemma arc_eq (hx : x ∈ arc a b B p) : arc a b B p = arc a b B x := by
  have h : fibre a b B x = fibre a b B p := by
    unfold fibre
    rw [(on_arc hx).2.1, (on_arc hx).2.2]
  exact (connectedComponentIn_eq hx).trans (by unfold arc; rw [h])

lemma arc_rank_eq (hx : x ∈ arc a b B p) : arcRank a b B p = arcRank a b B x :=
  congrArg (rankOn a b) (arc_eq hx)

lemma propagate {S : Set Point} {P : Point → Prop} (hc : IsPreconnected S)
    (h : ∀ x ∈ S, ∀ᶠ y in 𝓝[S] x, P x ↔ P y) (hp : p ∈ S) (h₀ : P p) :
    ∀ x ∈ S, P x := fun _ hx =>
  (hc.induction₂ (fun u v => P u ↔ P v) h (fun _ _ _ _ _ _ => Iff.trans)
    (fun _ _ _ _ => Iff.symm) hp hx).mp h₀

lemma analytic_parameter (ho : IsOpen B) (hp : p ∈ B)
    (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hc : AnalyticAt ℝ c p)
    (hr : gradient c p ⬝ᵥ tangent a b p ≠ 0) :
    ∃ γ : ℝ → Point, γ (c p) = p ∧ AnalyticAt ℝ γ (c p) ∧
      (∀ᶠ t in 𝓝 (c p), γ t ∈ arc a b B p ∧ c (γ t) = t) ∧
      ∀ᶠ x in 𝓝 p, a x = a p → b x = b p → γ (c x) = x := by
  obtain ⟨L,hL⟩ := triple_invertible ha.contDiffAt hb.contDiffAt hc.contDiffAt hr
  have hf : ContDiffAt ℝ ω (tripleMap a b c) p := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact ha.contDiffAt
    · exact hb.contDiffAt
    · exact hc.contDiffAt
  have hd := hf.hasStrictFDerivAt hL (by decide)
  let f := hf.localInverse hL (by decide)
  let l := fun t => ![a p,b p,t]
  have hl : ContDiff ℝ ω l := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_id
  have hgf : ContDiffAt ℝ ω f (l (c p)) := hf.to_localInverse hL (by decide)
  let γ := f ∘ l
  have hγ : AnalyticAt ℝ γ (c p) := (hgf.comp (c p) hl.contDiffAt).analyticAt
  have hself : γ (c p) = p := hf.localInverse_apply_image hL (by decide)
  have he : ∀ᶠ y in 𝓝 (l (c p)), tripleMap a b c (f y) = y := hd.eventually_right_inverse
  have h : ∀ᶠ t in 𝓝 (c p), tripleMap a b c (γ t) = l t :=
    hl.continuous.continuousAt.eventually he
  have h' := curve_in_arc (a := a) (b := b) ho hp hself
    (hγ.eventually_analyticAt.mono fun _ e => e.continuousAt)
    (h.mono fun _ e => ⟨congrFun e 0,congrFun e 1⟩)
  refine ⟨γ,hself,hγ,h'.and (h.mono fun _ e => congrFun e 2),?_⟩
  have hh : ∀ᶠ x in 𝓝 p, f (tripleMap a b c x) = x := hd.eventually_left_inverse
  filter_upwards [hh] with x hx ea eb
  unfold tripleMap at hx
  rw [ea, eb] at hx
  exact hx

lemma parametrise (ho : IsOpen B) (hx : x ∈ arc a b B p)
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (hr : regular a b x) :
    ∃ (i : Fin 3) (γ : ℝ → Point), γ (x i) = x ∧ AnalyticAt ℝ γ (x i) ∧
      (∀ᶠ t in 𝓝 (x i), γ t ∈ arc a b B p) ∧
      ∀ᶠ y in 𝓝[arc a b B p] x, γ (y i) = y := by
  obtain ⟨i,hi⟩ := regular_coordinate hr
  obtain ⟨γ,hγ,hd,hm,he⟩ := analytic_parameter (c := fun y => y i) ho (on_arc hx).1 ha hb
    (ContDiffAt.analyticAt (by fun_prop)) hi
  rw [arc_eq hx]
  refine ⟨i,γ,hγ,hd,hm.mono (fun _ h => h.1),?_⟩
  filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds he] with y hy h
  exact h (on_arc hy).2.1 (on_arc hy).2.2

lemma Z_of_arc_constant (ho : IsOpen B) (hp : p ∈ B)
    (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hc : AnalyticAt ℝ c p)
    (h : ∀ y ∈ arc a b B p, c y = c p) : Z a b c p = 0 := by
  rw [Z_scalar _ _ hc.differentiableAt]
  by_contra hz
  obtain ⟨γ,_,_,hm,_⟩ := analytic_parameter ho hp ha hb hc hz
  obtain ⟨l,r,hlr,hh⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
  obtain ⟨t,ht,ht'⟩ := exists_between hlr.2
  have h' := hh (show t ∈ Ioo l r from ⟨hlr.1.trans ht,ht'⟩)
  exact ht.ne ((h _ h'.1).symm.trans h'.2)

end Heat.Helmholtz
