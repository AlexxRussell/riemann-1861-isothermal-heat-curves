module

public import Heat.Flows.ReducedOrder

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}

abbrev Family := (z : Labels) → germs z

variable {u v : Family}

/-- A family of germs is locally represented by a single analytic
function. This allows the mark to lie on the zero set of a leading
coefficient without changing the differential order. -/
def Coherent (p : Labels) (u : Family) : Prop :=
  ∃ F : Labels → ℝ, ∀ᶠ z in 𝓝 p, ∃ h : AnalyticAt ℝ F z, Bivariate.atPoint h = u z

namespace Coherent

lemma zero : Coherent p (fun _ => 0) :=
  ⟨fun _ => 0,Eventually.of_forall fun _ => ⟨analyticAt_const,rfl⟩⟩

lemma one : Coherent p (fun _ => 1) :=
  ⟨fun _ => 1,Eventually.of_forall fun _ => ⟨analyticAt_const,rfl⟩⟩

lemma add (hu : Coherent p u) (hv : Coherent p v) : Coherent p (fun z => u z + v z) := by
  obtain ⟨F,hF⟩ := hu
  obtain ⟨G,hG⟩ := hv
  refine ⟨fun z => F z + G z,?_⟩
  filter_upwards [hF,hG] with z ⟨hf,hf'⟩ ⟨hg,hg'⟩
  exact ⟨hf.add hg,by rw [←hf',←hg'];rfl⟩

lemma sub (hu : Coherent p u) (hv : Coherent p v) : Coherent p (fun z => u z - v z) := by
  obtain ⟨F,hF⟩ := hu
  obtain ⟨G,hG⟩ := hv
  refine ⟨fun z => F z - G z,?_⟩
  filter_upwards [hF,hG] with z ⟨hf,hf'⟩ ⟨hg,hg'⟩
  exact ⟨hf.sub hg,by rw [←hf',←hg'];rfl⟩

lemma mul (hu : Coherent p u) (hv : Coherent p v) : Coherent p (fun z => u z * v z) := by
  obtain ⟨F,hF⟩ := hu
  obtain ⟨G,hG⟩ := hv
  refine ⟨fun z => F z * G z,?_⟩
  filter_upwards [hF,hG] with z ⟨hf,hf'⟩ ⟨hg,hg'⟩
  exact ⟨hf.mul hg,by rw [←hf',←hg'];rfl⟩

lemma two : Coherent p (fun _ => 2) := by
  simpa only [one_add_one_eq_two] using (one (p := p)).add one

lemma derivative (hu : Coherent p u) (d : Labels) : Coherent p (fun z => diff d (u z)) := by
  obtain ⟨F,hF⟩ := hu
  refine ⟨step d F,?_⟩
  filter_upwards [hF] with z ⟨hf,hf'⟩
  exact ⟨step_analytic hf d,by rw [←hf',value]⟩

lemma value_cont (hu : Coherent p u) : ContinuousAt (fun z => evaluate z (u z)) p := by
  obtain ⟨F,hF⟩ := hu
  obtain ⟨hf,_⟩ := hF.self_of_nhds
  apply hf.continuousAt.congr
  filter_upwards [hF] with z ⟨h,he⟩
  rw [←he,evaluate_at]

lemma zero_near (hu : Coherent p u) (h : u p = 0) : ∀ᶠ z in 𝓝 p, u z = 0 := by
  obtain ⟨F,hF⟩ := hu
  obtain ⟨hf,e⟩ := hF.self_of_nhds
  have hv := (Bivariate.zero_iff hf).mp (e.trans h)
  filter_upwards [hF,eventually_eventually_nhds.mpr hv] with z ⟨h,he⟩ hz
  exact he.symm.trans ((Bivariate.zero_iff h).mpr hz)

lemma often (hu : Coherent p u) (h : u p ≠ 0) : ∃ᶠ z in 𝓝 p, evaluate z (u z) ≠ 0 := by
  obtain ⟨F,hF⟩ := hu
  obtain ⟨hf,e⟩ := hF.self_of_nhds
  rw [Filter.Frequently]
  intro he
  simp only [not_not] at he
  apply h
  rw [←e,Bivariate.zero_iff]
  filter_upwards [hF,he] with z ⟨hg,hg'⟩ hz
  rwa [←hg',evaluate_at] at hz

end Coherent

end Reduced
end Heat.Flows
