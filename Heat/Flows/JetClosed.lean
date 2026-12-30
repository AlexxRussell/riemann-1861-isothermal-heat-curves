module

public import Heat.Flows.JetSolution

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace JetSpace
open Thermal FiniteHeat Snapshot TopologicalSpace

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}
    {x : Point} {t : ℝ} {ho : IsOpen B} {hi : IsOpen I}


section
variable {X : Type} [Zero X] [UniformSpace X]
    {G : ℕ → C(I × B,X)} {g : C(I × B,X)}

lemma space_limit (ho : IsOpen B) (hi : IsOpen I) (h : Tendsto G atTop (𝓝 g)) (ht : t ∈ I) :
    TendstoLocallyUniformlyOn (fun n => recover (G n) t) (recover g t) atTop B := by
  let : LocallyCompactSpace B := ho.locallyCompactSpace
  let : LocallyCompactSpace I := hi.locallyCompactSpace
  have hs := (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp h).comp
    (fun x : B => ((⟨t,ht⟩ : I),x)) (by fun_prop)
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  simpa only [Function.comp_def,fun (U : C(I × B,X)) (x : B) => recover_mem U ht x.property] using hs

lemma time_limit (ho : IsOpen B) (hi : IsOpen I) (h : Tendsto G atTop (𝓝 g)) (hx : x ∈ B) :
    TendstoLocallyUniformlyOn (fun n t => recover (G n) t x) (fun t => recover g t x) atTop I := by
  let : LocallyCompactSpace B := ho.locallyCompactSpace
  let : LocallyCompactSpace I := hi.locallyCompactSpace
  have hs := (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp h).comp
    (fun t : I => (t,(⟨x,hx⟩ : B))) (by fun_prop)
  rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
  simpa only [Function.comp_def,fun (U : C(I × B,X)) (t : I) => recover_mem U t.property hx] using hs

end

/-- A limit of compatible records in the compact-open topology is
compatible. Both differentiation rules survive the limit. -/
theorem closed (ho : IsOpen B) (hi : IsOpen I) (E : Point → Point → Prop) :
    IsClosed {F : Ambient B I | Equations E F} := by
  let : LocallyCompactSpace B := ho.locallyCompactSpace
  let : LocallyCompactSpace I := hi.locallyCompactSpace
  apply isSeqClosed_iff_isClosed.mp
  intro G g hg ht
  have he (n : ℕ) : Equations E (G n) := hg n
  have hl l := tendsto_pi_nhds.mp ht l
  constructor
  · intro l t ht' x hx
    have hd := ((spatial_cont ho hi l).tendsto _).comp ht
    exact hasFDerivAt_of_tendstoLocallyUniformlyOn ho (space_limit ho hi hd ht')
      (fun n y hy => (he n).dx l t ht' y hy)
      (fun _ hy => (space_limit ho hi (hl l) ht').tendsto_at hy) hx
  · intro l t ht' x hx
    have hd := ((temporal_cont l).tendsto _).comp ht
    exact hasDerivAt_of_tendstoLocallyUniformlyOn hi (time_limit ho hi hd hx)
      (Eventually.of_forall fun n s hs => (he n).dt l s hs x hx)
      (fun _ hs => (time_limit ho hi (hl l) hx).tendsto_at hs) ht'
  intro t ht' x hx y hy hxy
  have hv := space_limit ho hi (hl []) ht'
  exact tendsto_nhds_unique_of_eventuallyEq (hv.tendsto_at hx) (hv.tendsto_at hy)
    (Eventually.of_forall fun n => (he n).desc t ht' x hx y hy hxy)

end JetSpace
end Heat.Flows
