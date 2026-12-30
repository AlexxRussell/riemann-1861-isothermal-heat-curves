module

public import Heat.Flows.RadialResponse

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

/-- One witness works simultaneously for every nonempty open time set,
even on domains approaching the axis or the centre. -/
theorem homogeneous (h : Orthogonal B a b (fun r => κ/r) μ₀ η₀)
    (hc : IsPreconnected B) (hk : 0 ≤ κ) (hp : ∀ x ∈ B, 0 < a x)
    (hu : ∀ s ∈ a '' B, μ₀ s = μ/s^2 + ν) (hv : ∀ s ∈ a '' B, η₀ s = δ * μ₀ s) :
    ∃ u, Realizes B a b u := by
  have hj : ∀ s ∈ a '' B, 0 < s := by
    rintro _ ⟨x,hx,rfl⟩
    exact hp x hx
  obtain ⟨l,m,H⟩ := exists_chain hj κ μ
  have hm : Good (a '' B) univ (mode ν l m) := valid H.left H.right ν
  refine ⟨_,realizes h hc (response_good hm κ δ) hm ?_ ?_⟩
  · intro t _ s hs
    have ht := H.heat hs ν t
    rw [← hu _ hs] at ht
    exact ⟨by rw [hv _ hs]; exact response_heat hm hs (hj _ hs) ht δ,ht⟩
  intro I hi ht x hx
  have hs := mem_image_of_mem a hx
  exact response_active hi ht hk (H.left _ hs) (H.right _ hs) (H.nonzero _ hs) (hp _ hx) _ _ _

theorem radial_dimension (h : Orthogonal B a b (fun r => κ/r) μ₀ η₀)
    (hk : 0 ≤ κ) (hp : ∀ x ∈ B, 0 < a x) (hb : B.Nonempty) (hi : IsOpen I) (ht : I.Nonempty)
    (he : Six.Pencil.Fits B a b E) : ¬ FiniteDimensional ℝ (Fields.space h.dom hi E) := by
  apply Transnormal.infinite h.chart h.unit _ hk hb hi ht he
  intro y hy
  rw [h.firstLap y hy]
  have hh := hp _ hy
  field_simp

end RadialModes
end Transnormal
end Heat.Flows
