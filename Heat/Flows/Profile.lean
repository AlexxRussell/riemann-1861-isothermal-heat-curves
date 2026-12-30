module

public import Heat.Flows.Descent

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! A global reduction with a single affine line of Gram matrices over
each label. The transverse equation and the evolution equation are
necessary and sufficient. -/

namespace Quadratic

abbrev Profile := ℝ → Labels → ℝ

def pull (f g : Scalar) (F : Profile) : ℝ → Scalar := fun t => F t ∘ pair f g

structure Model (f g : Scalar) (r s : ℝ) (d : Point) (A : Labels → Point) : Prop where
  first : OfDegreeTwo f r
  second : OfDegreeTwo g s
  image : ∀ p, ∃ k : ℝ, gram f g p = A (pair f g p) + k • d

def Equations (U : Set Labels) (I : Set ℝ) (r s : ℝ) (d : Point)
    (A : Labels → Point) (F : Profile) : Prop :=
  ∀ t ∈ I, ∀ q ∈ U, ContDiffAt ℝ 2 (F t) q ∧ normal (F t) q ⬝ᵥ d = 0 ∧
    HasDerivAt (fun u => F u q)
      (normal (F t) q ⬝ᵥ A q + fderiv ℝ (F t) q ![r,s]) t

variable {f g : Scalar} {B : Set Point} {I : Set ℝ} {r s : ℝ} {d : Point}
    {A : Labels → Point} {F : Profile} {u : ℝ → Scalar}

theorem variation {p : Point} (hr : globalRank f g B p = 2) :
    ∃ x ∈ fibre f g B p, gram f g x ≠ gram f g p := by
  by_contra! h
  have he : globalRank f g B p = 1 :=
    rankOn_one (fun x hx y hy => (h x hx).trans (h y hy).symm)
  omega

lemma Model.lap (hm : Model f g r s d A) {p : Point} {t k : ℝ}
    (hk : gram f g p = A (pair f g p) + k • d)
    (hf : ContDiffAt ℝ 2 (F t) (pair f g p)) :
    laplacian (pull f g F t) p =
      (normal (F t) (pair f g p) ⬝ᵥ A (pair f g p) +
      fderiv ℝ (F t) (pair f g p) ![r,s]) + k * (normal (F t) (pair f g p) ⬝ᵥ d) := by
  unfold pull
  rw [lap_chain hm.first.smooth.contDiffAt hm.second.smooth.contDiffAt hf,hk,
    dotProduct_add,dotProduct_smul,smul_eq_mul]
  have hd : drift f g p = ![r,s] := by rw [drift,pair,hm.first.lap,hm.second.lap]
  rw [hd]
  ring

theorem Model.sufficient (hm : Model f g r s d A) (he : Equations (pair f g '' B) I r s d A F) :
    CaloricOn B I (pull f g F) := by
  intro t ht p hp
  obtain ⟨hd,hz,he'⟩ := he t ht _ (mem_image_of_mem _ hp)
  obtain ⟨k,hk⟩ := hm.image p
  have hpair : ContDiffAt ℝ 2 (pair f g) p := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact hm.first.smooth.contDiffAt
    · exact hm.second.smooth.contDiffAt
  refine ⟨hd.comp p hpair,?_⟩
  rw [hm.lap hk hd,hz,mul_zero,add_zero]
  exact he'

theorem Model.necessary (hm : Model f g r s d A)
    (hr : ∀ p ∈ B, globalRank f g B p = 2)
    (hf : ∀ t ∈ I, ∀ q ∈ pair f g '' B, ContDiffAt ℝ 2 (F t) q)
    (hu : CaloricOn B I (pull f g F)) :
    Equations (pair f g '' B) I r s d A F := by
  rintro t ht q ⟨p,hp,rfl⟩
  have hd := hf t ht _ (mem_image_of_mem _ hp)
  obtain ⟨x,hx,hne⟩ := variation (hr p hp)
  have he : pair f g x = pair f g p := pair_eq_iff.mpr hx.2
  obtain ⟨k,hk⟩ := hm.image p
  obtain ⟨l,hl⟩ := hm.image x
  have hm' : k ≠ l := by
    intro h
    apply hne
    rw [hk,hl,he,h]
  have h₁ := (hu t ht p hp).2
  have h₂ := (hu t ht x hx.1).2
  have hd' : ContDiffAt ℝ 2 (F t) (pair f g x) := by rwa [he]
  rw [hm.lap hk hd] at h₁
  rw [hm.lap hl hd'] at h₂
  simp only [pull,Function.comp_apply,he] at h₁ h₂
  have hn := h₁.unique h₂
  have hz : normal (F t) (pair f g p) ⬝ᵥ d = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hm')
    linear_combination hn
  rw [hz,mul_zero,add_zero] at h₁
  exact ⟨hd,hz,h₁⟩

lemma pull_basic (t : ℝ) : basicOnArcs f g B (pull f g F t) := by
  apply on_components
  intro p _ q _ he
  exact congrArg (F t) he

theorem caloric_congr {v : ℝ → Scalar} (ho : IsOpen B) (hi : IsOpen I)
    (he : ∀ t ∈ I, ∀ x ∈ B, u t x = v t x) (hu : CaloricOn B I u) : CaloricOn B I v := by
  intro t ht x hx
  have hs : v t =ᶠ[𝓝 x] u t := by
    filter_upwards [ho.mem_nhds hx] with y hy
    exact (he t ht y hy).symm
  refine ⟨(hu t ht x hx).1.congr_of_eventuallyEq hs,?_⟩
  rw [lap_congr hs]
  apply (hu t ht x hx).2.congr_of_eventuallyEq
  filter_upwards [hi.mem_nhds ht] with t' ht'
  exact (he t' ht' x hx).symm


/-- Across disconnected fibres a single analytic spatial slice descends.
The profile on the actual label image is C², with no extension requirement
outside this open set. -/
theorem Model.reduction (hm : Model f g r s d A)
    (ho : IsOpen B) (hc : Convex ℝ B) (hi : IsOpen I)
    (hr : ∀ p ∈ B, regular f g p) (hv : ∀ p ∈ B, globalRank f g B p = 2)
    (hu : ∀ t ∈ I, AnalyticOnNhd ℝ (u t) B) :
    CaloricOn B I u ∧ (∀ t ∈ I, basicOnArcs f g B (u t)) ↔
      ∃ F, Equations (pair f g '' B) I r s d A F ∧
        ∀ t ∈ I, ∀ p ∈ B, u t p = pull f g F t p := by
  constructor
  · rintro ⟨hc',hb⟩
    have h (t) (ht : t ∈ I) := global_profile ho (fun _ _ => hm.first.smooth.contDiffAt)
      (fun _ _ => hm.second.smooth.contDiffAt) hr (fun p hp => (hc' t ht p hp).1)
      (fun _ hp _ hq => descent ho hc hm.first hm.second hr (hu _ ht) (hb _ ht) hp hq)
    choose! F hf he using h
    exact ⟨F,hm.necessary hv hf (caloric_congr ho hi he hc'),he⟩
  · rintro ⟨F,hf,he⟩
    refine ⟨caloric_congr ho hi (fun t ht p hp => (he _ ht _ hp).symm)
      (hm.sufficient hf),?_⟩
    intro t ht
    apply on_components
    intro x hx y hy h
    rw [he _ ht _ hx,he _ ht _ hy]
    exact congrArg (F t) h

end Quadratic
end Heat.Flows
