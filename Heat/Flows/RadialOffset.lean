module

public import Heat.Flows.RadialCompensation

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

lemma offset_space (hs : 0 < s) (κ α β ν t : ℝ) :
    deriv (offset κ α β ν t) s = deriv (wave κ t) s + deriv (compensation α β) s := by
  have ha := (wave_good (I := univ) (J := univ) κ).spatial t (mem_univ _) s (mem_univ _)
  have hb := compensation_analytic hs α β
  exact (ha.differentiableAt.hasDerivAt.add (hb.differentiableAt.hasDerivAt.add_const _)).deriv

lemma offset_heat (hs : 0 < s) (κ α β ν t : ℝ) :
    time (offset κ α β ν) t s = radial (fun r => κ/r) (offset κ α β ν t) s +
      (((κ-1)*(α+β*log s)+β)/s^2 + ν) := by
  have hm := wave_good (I := univ) (J := univ) κ
  have h₀ : time (offset κ α β ν) t s = time (wave κ) t s + ν := by
    have hv : HasDerivAt (fun r => ν*r) ν t := by simpa using (hasDerivAt_id' t).const_mul ν
    exact ((hm.has_time (mem_univ t) (mem_univ s)).add (hv.const_add _)).deriv
  have ha := hm.spatial t (mem_univ _) s (mem_univ _)
  have hb := compensation_analytic hs α β
  have h₁ : deriv (offset κ α β ν t) =ᶠ[𝓝 s] fun r =>
      deriv (wave κ t) r + deriv (compensation α β) r :=
    (isOpen_Ioi.eventually_mem hs).mono fun _ hu => offset_space hu _ _ _ _ _
  have h₂ := ((ha.deriv.differentiableAt.hasDerivAt.add
    hb.deriv.differentiableAt.hasDerivAt).congr_of_eventuallyEq h₁).deriv
  rw [h₀,wave_equation (g := fun r => κ/r) (by field_simp : s * (κ/s) = κ)]
  have he := compensation_lap hs κ α β
  unfold radial at he ⊢
  rw [h₂,h₁.self_of_nhds]
  linear_combination -he

end RadialModes
end Transnormal
end Heat.Flows
