module

public import Heat.Flows.AvoidSquare

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Avoid
open TopologicalSpace

variable {V : Type} [AddCommGroup V] [Module ℝ V] {ι : Type} {k : ℕ}

variable {d : ℕ} {P : Signal V ι d} {b : Space d → ι → ℝ} {K : Set (Space d)}
    {a : Fin k → ι} {J : Space k →ₗ[ℝ] V} {x : Space d}


theorem lower (hi : (square P a J x).IsInvertible) : high (LinearMap.range (P x)) k := by
  have hs : Function.Surjective (square P a J x) := by
    obtain ⟨e,he⟩ := hi
    rw [←he]
    exact e.surjective
  have hh : Function.Surjective (sample (LinearMap.range (P x)) a) := by
    intro u
    obtain ⟨v,hv⟩ := hs u
    exact ⟨⟨P x (J v),J v,rfl⟩,hv⟩
  rintro ⟨hf,hn⟩
  have he := LinearMap.finrank_le_finrank_of_surjective hh
  rw [show Module.finrank ℝ (Space k) = k from Module.finrank_fin_fun ℝ] at he
  exact hn.not_ge he

theorem persists (hp : smooth P x) (hr : high (LinearMap.range (P x)) k) :
    ∀ᶠ y in 𝓝 x, high (LinearMap.range (P y)) k := by
  obtain ⟨a,J,hJ⟩ := rightInverse P hr
  exact (invertible_near P a J hp hJ).mono fun _ hi => lower hi

end Avoid
end Heat.Flows
