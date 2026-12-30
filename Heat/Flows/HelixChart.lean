module

public import Heat.Flows.HelixScaled
public import Heat.Flows.TransRegime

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


namespace Translation
variable {l m n z : ℝ → ℝ} {k d μ α β γ δ : ℝ} {v w : Coeff 4}

namespace Helix
open Heat.Weighted Polar
variable {θ : Scalar} {c : Point} {ρ : ℝ}

variable (h : Polar.Branch B θ) (hx : x ∈ B)
include h hx

lemma gram_eq (k : ℝ) : gram (scaled k θ) (level k) x =
    fourthMetric (k^2) (pair (scaled k θ) (level k) x) +
      (1/(r x)^2+k^2) • Split.last := by
  rw [gram,scaled_norm h hx,product h hx,level_norm (h.away _ hx)]
  funext i
  fin_cases i <;> simp [fourthMetric,Split.last,pair]

lemma drift_eq (k : ℝ) : drift (scaled k θ) (level k) x =
    fourthDrift (k^2) (pair (scaled k θ) (level k) x) := by
  rw [drift,pair,scaled_lap h hx,level_lap (h.away _ hx)]
  rfl

lemma recover (hk : k ≠ 0) {y : Point} (hy : y ∈ B)
    (hf : scaled k θ y = scaled k θ x ∧ level k y = level k x)
    (hg : gram (scaled k θ) (level k) y = gram (scaled k θ) (level k) x) :
    y = x := by
  have he := congrFun hg 2
  change gradient (level k) y ⬝ᵥ gradient (level k) y =
    gradient (level k) x ⬝ᵥ gradient (level k) x at he
  rw [level_norm (h.away _ hy),level_norm (h.away _ hx),add_left_inj,one_div,one_div,
    _root_.inv_inj] at he
  have hr := (sq_eq_sq₀ (h.away _ hy).le (h.away _ hx).le).mp he
  have hz := hf.2
  rw [level,level,hr,add_right_inj,axial,axial,mul_right_inj' hk] at hz
  have ht := hf.1
  rw [scaled,scaled,hz,mul_left_inj' (show weight k (Z x) ≠ 0 from exp_ne_zero _)] at ht
  refine three_coords ?_ ?_ hz
  · rw [← h.x _ hy,hr,ht,h.x _ hx]
  rw [← h.y _ hy,hr,ht,h.y _ hx]

theorem ranks (hk : k ≠ 0) : TwoRanks (scaled k θ) (level k) B x := by
  have hd : Split.last ≠ 0 := by
    intro e
    exact one_ne_zero (congrFun e 2 : (1:ℝ) = 0)
  refine rank_two_by_rigidity h.dom hx (scaled_analytic h hx k).contDiffAt
    (level_analytic (h.away _ hx) k).contDiffAt (independent h hx k) hd ?_ ?_
  · intro y hy
    refine ⟨(1/(r y)^2+k^2)-(1/(r x)^2+k^2),?_⟩
    rw [gram_eq h hy.1,gram_eq h hx,pair_eq_iff.mpr hy.2,sub_smul]
    abel
  intro s hs _ _ hg y hy
  exact recover h hx hk (hs hy).1 (hs hy).2 (hg y hy)

omit hx in
theorem chart (hk : k ≠ 0) : Chart (fourth (k^2)) B (scaled k θ) (level k) where
  dom := h.dom
  first := fun _ hy => scaled_analytic h hy k
  second := fun _ hy => level_analytic (h.away _ hy) k
  reg := fun _ hy => independent h hy k
  image := by
    intro y hy
    refine ⟨_,gram_eq h hy k,?_⟩
    rw [drift_eq h hy,Pi.zero_apply,smul_zero,add_zero]
    rfl
  varies := by
    intro U hu ho y hy
    have hh : Polar.Branch U θ := ⟨ho,fun _ hz => h.away _ (hu hz),fun _ hz => h.ana _ (hu hz),
      fun _ hz => h.x _ (hu hz),fun _ hz => h.y _ (hu hz)⟩
    exact (ranks hh hy hk).1

end Helix
end Translation
end Transnormal
end Heat.Flows
