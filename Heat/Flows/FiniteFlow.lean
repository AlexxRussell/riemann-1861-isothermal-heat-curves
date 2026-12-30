module

public import Heat.Flows.FiniteCoordinates

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace FiniteHeat
open Snapshot Heat.Helmholtz Quadratic Thermal
open scoped ContDiff

variable {B : Set Point} {I : Set ℝ} {a b f g : Scalar} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {t : ℝ} {n : ℕ}

variable {ho : IsOpen B}

def flow (e : core ho E ≃ₗ[ℝ] Coeff n) (v : Coeff n) (t : ℝ) : Scalar :=
  field e (evolve (matrix e) v t)

lemma field_sum (e : core ho E ≃ₗ[ℝ] Coeff n) (w : Coeff n) (x : Point) :
    field e w x = ∑ i, w i * field e (Pi.single i 1) x := by
  conv_lhs => rw [pi_eq_sum_univ' w,map_sum,Finset.sum_apply]
  simp only [map_smul,Pi.smul_apply,smul_eq_mul]

lemma flow_analytic (e : core ho E ≃ₗ[ℝ] Coeff n) (v : Coeff n) (t : ℝ)
    {x : Point} (hx : x ∈ B) : AnalyticAt ℝ (Function.uncurry (flow e v)) (t,x) := by
  let W := evolve (matrix e) v
  have he : Function.uncurry (flow e v) =
      fun z : ℝ × Point => ∑ i, W z.1 i * field e (Pi.single i 1) z.2 :=
    funext fun z => field_sum e _ _
  rw [he]
  apply Finset.analyticAt_fun_sum
  intro i _
  have hw : ContDiffAt ℝ ω (fun z : ℝ × Point => W z.1 i) (t,x) :=
    (contDiffAt_pi.mp (show ContDiffAt ℝ ω W t from
      (evolve_analytic _ _ _).contDiffAt) i).comp (t,x) contDiffAt_fst
  have hf : ContDiffAt ℝ ω (fun z : ℝ × Point => field e (Pi.single i 1) z.2) (t,x) :=
    ((field_stable e _).spatial.1 x hx).contDiffAt.comp (t,x) contDiffAt_snd
  exact hw.analyticAt.mul hf.analyticAt

lemma flow_caloric (e : core ho E ≃ₗ[ℝ] Coeff n) (v : Coeff n) (I : Set ℝ) :
    CaloricOn B I (flow e v) := by
  intro t _ x hx
  refine ⟨((field_stable e _).spatial.1 _ hx).contDiffAt,?_⟩
  let L := LinearMap.toContinuousLinearMap
    ((LinearMap.proj x : Scalar →ₗ[ℝ] ℝ).comp (field e))
  unfold flow
  rw [field_lap e _ hx]
  exact L.hasFDerivAt.comp_hasDerivAt t (evolve_deriv _ _ _)

theorem flow_solves (e : core ho E ≃ₗ[ℝ] Coeff n) (v : Coeff n) (hi : IsOpen I) :
    solves B E I (flow e v) :=
  ⟨(flow_caloric e v I).classical ho hi (fun t _ _ hx => (flow_analytic e v t hx).contDiffAt),
    fun _ _ => (field_stable e _).spatial.2⟩

theorem flow_injective (e : core ho E ≃ₗ[ℝ] Coeff n) {v w : Coeff n}
    (hn : I.Nonempty) (he : Agrees B I (flow e v) (flow e w)) : v = w := by
  obtain ⟨t,ht⟩ := hn
  apply evolve_injective (matrix e) t
  apply e.symm.injective
  apply Subtype.ext
  funext x
  rw [← field_at,← field_at]
  exact he t ht x.property

theorem classification (e : core ho E ≃ₗ[ℝ] Coeff n)
    (hi : IsOpen I) (hc : IsPreconnected I) (hn : I.Nonempty) :
    solves B E I u ↔ ∃! v : Coeff n, Agrees B I u (flow e v) := by
  constructor
  · intro h
    obtain ⟨w,he,hd⟩ := coefficients e hi h
    obtain ⟨t,ht⟩ := hn
    obtain ⟨v,hv⟩ := evolve_unique _ hi hc ht hd
    have hw : Agrees B I u (flow e v) := fun s hs => by
      rw [flow,← hv s hs]; exact he s hs
    exact ⟨v,hw,fun z hz => flow_injective e ⟨t,ht⟩ (fun r hr _ hx =>
      (hz r hr hx).symm.trans (hw r hr hx))⟩
  rintro ⟨v,hv,_⟩
  have hs := flow_solves e v hi
  exact ⟨hv.classical ho hi hs.1,fun s hr x hx y hy hxy =>
    (hv s hr hx).trans ((hs.2 s hr x hx y hy hxy).trans (hv s hr hy).symm)⟩


/-- If the Laplacian-stable spatial space is finite-dimensional, it
parametrizes all classical solutions on any connected open time interval. -/
theorem dimension (ho : IsOpen B) (E : Point → Point → Prop)
    [FiniteDimensional ℝ (core ho E)] (hi : IsOpen I) (hc : IsPreconnected I) (hn : I.Nonempty) :
    Dimension B I (solves B E I) (Module.finrank ℝ (core ho E)) := by
  let e := (Module.finBasis ℝ (core ho E)).equivFun
  apply dimension_of_solution (F := flow e)
  · intro v w t x
    simp only [flow,evolve,map_add,Pi.add_apply]
  · intro c v t x
    simp only [flow,evolve,map_smul,Pi.smul_apply,smul_eq_mul]
  · exact fun _ => classification e hi hc hn
  · exact fun _ _ => flow_injective e hn

theorem continues (ho : IsOpen B) (E : Point → Point → Prop)
    [FiniteDimensional ℝ (core ho E)] (hi : IsOpen I) (hc : IsPreconnected I)
    (hn : I.Nonempty) (hu : solves B E I u) :
    ∃ v, solves B E univ v ∧ Agrees B I u v ∧
      (∀ t : ℝ, ∀ x ∈ B, AnalyticAt ℝ (Function.uncurry v) (t,x)) ∧
      ∀ w, solves B E univ w → Agrees B I u w → Agrees B univ w v := by
  let e := (Module.finBasis ℝ (core ho E)).equivFun
  obtain ⟨c,hc',_⟩ := (classification e hi hc hn).mp hu
  refine ⟨_,flow_solves e c isOpen_univ,hc',fun t _ hx => flow_analytic e c t hx,?_⟩
  intro w hw he
  obtain ⟨d,hd,_⟩ := (classification e isOpen_univ isPreconnected_univ univ_nonempty).mp hw
  have heq : d = c := flow_injective e hn fun s hs x hx =>
    (hd s (mem_univ _) hx).symm.trans ((he s hs hx).symm.trans (hc' s hs hx))
  exact heq ▸ hd

end FiniteHeat
end Heat.Flows
