module

public import Heat.Flows.AvoidExtract

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Avoid
open TopologicalSpace

variable {V : Type} [AddCommGroup V] [Module ℝ V] {ι : Type} {k : ℕ}


abbrev Signal (V : Type) [AddCommGroup V] [Module ℝ V] (ι : Type) (d : ℕ) :=
  Space d → V →ₗ[ℝ] (ι → ℝ)

variable {d : ℕ} (P : Signal V ι d) (a : Fin k → ι)
    (J : Space k →ₗ[ℝ] V) {x : Space d}

def test (x : Space d) : V →ₗ[ℝ] Space k :=
  LinearMap.pi fun i => (LinearMap.proj (a i)).comp (P x)

lemma rightInverse (h : high (LinearMap.range (P x)) k) :
    ∃ (a : Fin k → ι) (J : Space k →ₗ[ℝ] V), (test P a x).comp J = LinearMap.id := by
  obtain ⟨a,ha⟩ := extract _ h
  refine ⟨a,LinearMap.exists_rightInverse_of_surjective _ (LinearMap.range_eq_top.mpr ?_)⟩
  intro v
  obtain ⟨⟨_,⟨u,rfl⟩⟩,hu⟩ := ha v
  exact ⟨u,hu⟩

def square (x : Space d) : Space k →L[ℝ] Space k :=
  ((test P a x).comp J).toContinuousLinearMap

def smooth (x : Space d) := ∀ u i, DifferentiableAt ℝ (fun z => P z u i) x

lemma test_diff (hx : smooth P x) (u : V) :
    DifferentiableAt ℝ (fun z => test P a z u) x :=
  differentiableAt_pi.mpr fun i => hx u (a i)

lemma square_diff (hx : smooth P x) : DifferentiableAt ℝ (square P a J) x := by
  let D (i : Fin k) := StrongDual.smulRightL ℝ (Space k) (Space k) (ContinuousLinearMap.proj i)
  have he : square P a J = ∑ i, fun z => D i (test P a z (J (Pi.single i 1))) := by
    funext z
    apply ContinuousLinearMap.ext
    intro v
    rw [Finset.sum_apply,_root_.sum_apply]
    change test P a z (J v) = ∑ i, v i • test P a z (J (Pi.single i 1))
    conv_lhs => rw [pi_eq_sum_univ' v]
    simp only [map_sum,map_smul]
  rw [he]
  exact DifferentiableAt.sum fun i _ => (D i).differentiableAt.comp x (test_diff P a hx _)

lemma invertible_near (hx : smooth P x) (he : (test P a x).comp J = LinearMap.id) :
    ∀ᶠ z in 𝓝 x, (square P a J z).IsInvertible := by
  have h : (square P a J x).IsInvertible := by
    unfold square
    rw [he]
    exact ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩
  exact (square_diff P a J hx).continuousAt.eventually h.eventually_nhds

end Avoid
end Heat.Flows
