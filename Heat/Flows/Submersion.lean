module

public import Heat.Flows.Glue

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Regular fibres contain a local C² arc with a prescribed noncritical
parameter. This applies also at points where one of the coordinates is zero. -/

variable {B : Set Point} {p : Point} {a b c : Scalar}

theorem local_parameter (ho : IsOpen B) (hp : p ∈ B)
    (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p) (hc : ContDiffAt ℝ 2 c p)
    (hr : gradient c p ⬝ᵥ (gradient a p ⨯₃ gradient b p) ≠ 0) :
    ∃ γ : ℝ → Point, γ (c p) = p ∧ ContDiffAt ℝ 2 γ (c p) ∧
      ∀ᶠ t in 𝓝 (c p), γ t ∈ connectedComponentIn (fibre a b B p) p ∧ c (γ t) = t := by
  obtain ⟨L,hL⟩ := triple_invertible ha hb hc hr
  have hf := triple_smooth ha hb hc
  have hd := hf.hasStrictFDerivAt hL (by decide)
  let f := hf.localInverse hL (by decide)
  let l := fun t => ![a p,b p,t]
  have hl : ContDiff ℝ 2 l := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i
    · exact contDiff_const
    · exact contDiff_const
    · exact contDiff_id
  have hgf : ContDiffAt ℝ 2 f (l (c p)) := hf.to_localInverse hL (by decide)
  let γ := f ∘ l
  have hγ : ContDiffAt ℝ 2 γ (c p) := hgf.comp (c p) hl.contDiffAt
  have hself : γ (c p) = p := hf.localInverse_apply_image hL (by decide)
  have he : ∀ᶠ y in 𝓝 (l (c p)), tripleMap a b c (f y) = y := hd.eventually_right_inverse
  have h : ∀ᶠ t in 𝓝 (c p), tripleMap a b c (γ t) = l t := hl.continuous.continuousAt.eventually he
  have ha' := curve_in_arc (a := a) (b := b) ho hp hself
    ((hγ.eventually (by decide)).mono fun _ he => he.continuousAt)
    (h.mono fun _ he => ⟨congrFun he 0,congrFun he 1⟩)
  exact ⟨γ,hself,hγ,ha'.and (h.mono fun _ he => congrFun he 2)⟩

theorem arc_not_singleton (ho : IsOpen B) (hp : p ∈ B)
    (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p) (hr : regular a b p) :
    ∃ x ∈ connectedComponentIn (fibre a b B p) p, x ≠ p := by
  obtain ⟨i,hi⟩ := regular_coordinate hr
  have hc : ContDiffAt ℝ 2 (fun x : Point => x i) p := by fun_prop
  obtain ⟨γ,_,_,hm⟩ := local_parameter ho hp ha hb hc hi
  obtain ⟨l,r,hlr,h⟩ := mem_nhds_iff_exists_Ioo_subset.mp hm
  obtain ⟨t,ht,ht'⟩ := exists_between hlr.2
  have hh := h (show t ∈ Ioo l r from ⟨hlr.1.trans ht,ht'⟩)
  exact ⟨γ t,hh.1,fun he => ht.ne ((congrFun he i).symm.trans hh.2)⟩

/-- For regular labels it is enough to check that a constant Gram matrix
on a connected subset of a fibre forces that subset to be a singleton. -/
theorem rank_two_by_rigidity (ho : IsOpen B) (hp : p ∈ B)
    (ha : ContDiffAt ℝ 2 a p) (hb : ContDiffAt ℝ 2 b p) (hr : regular a b p)
    {d : Point} (hd : d ≠ 0)
    (hl : ∀ x ∈ fibre a b B p, ∃ t : ℝ, gram a b x - gram a b p = t • d)
    (hu : ∀ s ⊆ fibre a b B p, IsPreconnected s → p ∈ s →
      (∀ x ∈ s, gram a b x = gram a b p) → ∀ x ∈ s, x = p) :
    arcRank a b B p = 2 ∧ globalRank a b B p = 2 := by
  have h₁ : globalRank a b B p ≤ 2 := rankOn_le_two (self_mem_fibre hp _ _) hd hl
  have h₂ : 2 ≤ arcRank a b B p := by
    have he : ∃ x ∈ connectedComponentIn (fibre a b B p) p, gram a b x ≠ gram a b p := by
      by_contra! h
      obtain ⟨x,hx,hn⟩ := arc_not_singleton ho hp ha hb hr
      exact hn (hu _ (connectedComponentIn_subset _ _) isPreconnected_connectedComponentIn
        (mem_connectedComponentIn (self_mem_fibre hp _ _)) h _ hx)
    obtain ⟨x,hx,hg⟩ := he
    exact two_le_rankOn (mem_connectedComponentIn (self_mem_fibre hp _ _)) hx hg
  have := arcRank_le_globalRank a b B p
  omega


end Heat.Flows
