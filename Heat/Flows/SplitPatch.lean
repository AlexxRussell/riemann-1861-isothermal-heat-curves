module

public import Heat.Flows.SplitDifferentiation
public import Heat.Helmholtz.EnvelopeGlue

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

variable {U : Set Labels} {I : Set ℝ} {F G : Profile} {f g : Labels → ℝ}
    {z : Labels} {i j : Fin 2} {t r : ℝ} {J : Set ℝ} {W V : ℝ → ℝ → ℝ}


open Heat.Helmholtz.Fiber.Envelope

def pick (i : Fin 2) (z : Labels) := z i
def axis (i : Fin 2) : Labels := Pi.single i 1
def proj (i : Fin 2) (U : Set Labels) := pick i '' U

lemma first_axis : axis 0 = e₁ := by
  funext k
  fin_cases k <;> simp [axis,e₁]
lemma second_axis : axis 1 = e₂ := by
  funext k
  fin_cases k <;> simp [axis,e₂]

lemma update_analytic (z : Labels) (i : Fin 2) (s : ℝ) :
    AnalyticAt ℝ (Function.update z i) s := by
  apply analyticAt_pi_iff.mpr
  intro j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact analyticAt_id
  simp only [Function.update_of_ne h]
  exact analyticAt_const

lemma open_label (i : Fin 2) (z : Labels) : OpenLabel (pick i) z := by
  refine ⟨(continuous_apply i).continuousAt,?_⟩
  intro P h
  have hc : Tendsto (Function.update z i) (𝓝 (z i)) (𝓝 z) := by
    simpa only [Function.update_eq_self] using (update_analytic z i (z i)).continuousAt.tendsto
  exact (hc.eventually h).mono fun _ hs => by simpa only [pick,Function.update_self] using hs

lemma proj_open (i : Fin 2) (ho : IsOpen U) : IsOpen (proj i U) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  exact (open_label i z).recover (· ∈ proj i U)
    ((ho.eventually_mem hz).mono fun _ hy => mem_image_of_mem _ hy)

lemma proj_connected (i : Fin 2) (hc : IsConnected U) : IsConnected (proj i U) :=
  hc.image (pick i) (continuous_apply i).continuousOn

lemma patch (ho : IsOpen U) (hz : z ∈ U) (i : Fin 2) :
    ∃ J : Set ℝ, IsOpen J ∧ IsPreconnected J ∧ z i ∈ J ∧
      ∀ᶠ y in 𝓝 z, y i ∈ J ∧ ∀ s ∈ J, Function.update y i s ∈ U := by
  let L := fun p : Labels × ℝ => Function.update p.1 i p.2
  have hl : Continuous L := by
    apply continuous_pi
    intro k
    by_cases hk : k = i
    · subst k
      simp only [L,Function.update_self]
      exact continuous_snd
    simp only [L,Function.update_of_ne hk]
    exact (continuous_apply k).comp continuous_fst
  have hp : L (z,z i) ∈ U := by simpa only [L,Function.update_eq_self] using hz
  obtain ⟨A,hA,C,hC,hAC⟩ := mem_nhds_prod_iff.mp (hl.continuousAt.eventually
    (ho.eventually_mem hp))
  obtain ⟨l,r,hlr,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hC
  refine ⟨_,isOpen_Ioo,isPreconnected_Ioo,hlr,?_⟩
  filter_upwards [hA,(continuous_apply i).continuousAt.eventually
    (isOpen_Ioo.eventually_mem hlr)] with y hy hy'
  exact ⟨hy',fun s hs => hAC (show (y,s) ∈ A ×ˢ C from ⟨hy,hsub hs⟩)⟩

end Split
end Heat.Flows
