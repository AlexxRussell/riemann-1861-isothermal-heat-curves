module

public import Heat.Flows.RadialOffset

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace RadialModes
variable {κ μ ν η α β δ A₀ B₀ : ℝ} {l m n : ℝ → ℝ}

variable {μ₀ η₀ : ℝ → ℝ}

theorem forced (h : Orthogonal B a b (fun s => κ/s) μ₀ η₀) (hc : IsPreconnected B)
    (hk : 0 ≤ κ) (hp : ∀ x ∈ B, 0 < a x)
    (hu : ∀ s ∈ a '' B, μ₀ s = 0)
    (hv : ∀ s ∈ a '' B, η₀ s = ((κ-1)*(α+β*log s)+β)/s^2 + ν) :
    ∃ u, Realizes B a b u := by
  have hj : ∀ s ∈ a '' B, 0 < s := by
    rintro _ ⟨x,hx,rfl⟩
    exact hp x hx
  have hm : Good (a '' B) univ (fun _ _ => 1) := Good.static (fun _ _ => analyticAt_const)
  refine ⟨_,realizes h hc (offset_good hj κ α β ν) hm ?_ ?_⟩
  · intro t _ s hs
    rw [hu _ hs,hv _ hs,mul_one]
    exact ⟨offset_heat (hj _ hs) κ α β ν t,by simp [time,radial]⟩
  intro I hi ht x hx
  obtain ⟨v,hv,w,hw,hn⟩ := two_times hi ht
  refine ⟨v,hv,w,hw,?_⟩
  simp [row,offset_space (hp _ hx),sub_eq_zero]
  exact wave_separates hk (hp _ hx).ne' hn

theorem sphere (h : Sphere B a b μ η) (hc : IsPreconnected B) (hp : ∀ x ∈ B, 0 < a x) :
    ∃ u, Realizes B a b u := by
  by_cases hm : μ = 0
  · apply forced (α := η) (β := 0) (ν := 0) h hc (by norm_num) hp
    · intro s _
      simp [hm]
    intro s _
    ring
  apply homogeneous (μ := μ) (ν := 0) (δ := η/μ) h hc (by norm_num) hp
  · intro s _
    ring
  intro s _
  rw [← mul_div_assoc,div_mul_cancel₀ _ hm]

theorem cylinder (h : Cylinder B a b μ ν α β) (hc : IsPreconnected B)
    (hp : ∀ x ∈ B, 0 < a x) (he : ν*α = μ*β) :
    ∃ u, Realizes B a b u := by
  by_cases hm : μ = 0
  · by_cases hn : ν = 0
    · apply forced (α := 0) (β := α) (ν := β) h hc zero_le_one hp
      · intro s _
        simp [hm,hn]
      intro s _
      ring
    apply homogeneous (μ := μ) (ν := ν) (δ := β/ν) h hc zero_le_one hp (fun _ _ => rfl)
    intro s _
    have hz : α = 0 := (mul_eq_zero.mp (show ν*α = 0 by rw [he,hm,zero_mul])).resolve_left hn
    simp [hm,hz,div_mul_cancel₀ _ hn]
  apply homogeneous (μ := μ) (ν := ν) (δ := α/μ) h hc zero_le_one hp (fun _ _ => rfl)
  intro s _
  have hu : α / μ * ν = β := by
    rw [div_mul_eq_mul_div,div_eq_iff hm]
    linarith
  rw [mul_add,← mul_div_assoc,div_mul_cancel₀ _ hm,hu]

end RadialModes
end Transnormal
end Heat.Flows
