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


def offset (b : Space d → ι → ℝ) (x : Space d) :=
  ∀ i, DifferentiableAt ℝ (fun z => b z i) x

def bad (P : Signal V ι d) (b : Space d → ι → ℝ) (a : Fin k → ι)
    (J : Space k →ₗ[ℝ] V) (u : V) (x : Space d) : Space k :=
  (square P a J x).inverse (-(test P a x u + fun i => b x (a i)))

lemma determined (hi : (square P a J x).IsInvertible) (u : V) (v : Space k)
    (hz : P x (u + J v) + b x = 0) : bad P b a J u x = v := by
  apply hi.inverse_apply_eq.mpr
  funext i
  rw [map_add] at hz
  have he := congrFun hz (a i)
  change P x u (a i) + P x (J v) (a i) + b x (a i) = 0 at he
  change -(P x u (a i) + b x (a i)) = P x (J v) (a i)
  linarith

lemma bad_diff (hi : (square P a J x).IsInvertible) (hp : smooth P x)
    (hb : offset b x) (u : V) : DifferentiableAt ℝ (bad P b a J u) x := by
  have hh := (hi.contDiffAt_map_inverse (n := 1)).differentiableAt one_ne_zero
  have ha : DifferentiableAt ℝ (fun z => fun i => b z (a i)) x :=
    differentiableAt_pi.mpr fun i => hb (a i)
  exact (hh.comp x (square_diff P a J hp)).clm_apply ((test_diff P a hp u).add ha).neg

/-- A thinning assumption directly in terms of Hausdorff dimension
also works on compact sets without a manifold structure. -/
theorem choices (hi : ∀ x ∈ K, (square P a J x).IsInvertible)
    (hp : ∀ x ∈ K, smooth P x) (hb : ∀ x ∈ K, offset b x)
    (hd : dimH K < k) (u : V) : Dense (bad P b a J u '' K)ᶜ := by
  have hg : DifferentiableOn ℝ (bad P b a J u) K := fun z hz =>
    (bad_diff (hi z hz) (hp z hz) (hb z hz) u).differentiableWithinAt
  apply hg.dense_compl_image_of_dimH_lt_finrank
  rwa [show Module.finrank ℝ (Space k) = k from Module.finrank_fin_fun ℝ]

end Avoid
end Heat.Flows
