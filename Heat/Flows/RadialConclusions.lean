module

public import Heat.Flows.RadialPlane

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

theorem plane (h : Plane B a b μ η) (hc : IsPreconnected B) : ∃ u, Realizes B a b u := by
  obtain ⟨δ,ν,he⟩ : ∃ δ ν : ℝ, ∀ t, δ*μ*exp (μ*t) + ν = η*exp (μ*t) := by
    by_cases hm : μ = 0
    · exact ⟨0,η,by intro t; simp [hm]⟩
    exact ⟨η/μ,0,by intro t; rw [div_mul_cancel₀ _ hm,add_zero]⟩
  obtain ⟨hl,hm⟩ := plane_valid (J := a '' B) (I := univ) μ δ ν
  refine ⟨_,realizes h hc hl hm ?_ ?_⟩
  · intro t _ s _
    have ht : time (planeMode μ) t s = μ * exp (μ*t) := by
      refine (((hasDerivAt_id' t).const_mul μ).exp).deriv.trans ?_
      ring
    rw [plane_time,ht,radial,plane_second]
    unfold planeMode
    refine ⟨?_,by simp [radial]⟩
    simp only [zero_mul,add_zero]
    linarith [he t]
  intro I hi ht x _
  apply active_of_modes (A := 5*(a x)^4) (B := 60*(a x)^2) (C := 60)
    (G := 0) (H := 0) (k := μ) (d := 1) (e := 0)
    hi ht _ (Or.inl one_ne_zero) _ (by norm_num)
  · intro t _
    simp [planeMode]
  intro t _
  rw [row,plane_space]
  unfold planeMode
  simp
  ring

theorem plane_dimension (h : Plane B a b μ η) (hb : B.Nonempty)
    (hi : IsOpen I) (ht : I.Nonempty) (he : Six.Pencil.Fits B a b E) :
    ¬ FiniteDimensional ℝ (Fields.space h.dom hi E) := by
  apply Transnormal.infinite h.chart h.unit _ le_rfl hb hi ht he
  intro y hy
  rw [h.firstLap y hy,mul_zero]

theorem sphere_dimension (h : Sphere B a b μ η) (hp : ∀ x ∈ B, 0 < a x)
    (hb : B.Nonempty) (hi : IsOpen I) (ht : I.Nonempty) (he : Six.Pencil.Fits B a b E) :
    ¬ FiniteDimensional ℝ (Fields.space h.dom hi E) :=
  radial_dimension h (by norm_num) hp hb hi ht he

theorem cylinder_dimension (h : Cylinder B a b μ ν α β) (hp : ∀ x ∈ B, 0 < a x)
    (hb : B.Nonempty) (hi : IsOpen I) (ht : I.Nonempty) (he : Six.Pencil.Fits B a b E) :
    ¬ FiniteDimensional ℝ (Fields.space h.dom hi E) :=
  radial_dimension h zero_le_one hp hb hi ht he

end RadialModes
end Transnormal
end Heat.Flows
