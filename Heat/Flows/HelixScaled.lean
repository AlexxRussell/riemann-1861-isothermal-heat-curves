module

public import Heat.Flows.HelixLevel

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

lemma scaled_analytic (k : ℝ) : AnalyticAt ℝ (scaled k θ) x :=
  (h.ana _ hx).mul (show AnalyticAt ℝ (weight k ∘ Heat.Weighted.Z) x by
    apply ContDiffAt.analyticAt
    unfold weight Heat.Weighted.Z
    fun_prop)

lemma scaled_grad (k : ℝ) :
    gradient (scaled k θ) x = weight k (Heat.Weighted.Z x) • gradient θ x + (-k * scaled k θ x) • gradient Heat.Weighted.Z x := by
  have hw : DifferentiableAt ℝ (weight k ∘ Heat.Weighted.Z) x := by unfold weight Heat.Weighted.Z;fun_prop
  refine (Heat.Weighted.grad_mul (h.ana _ hx).differentiableAt hw).trans ?_
  rw [weight_grad,smul_smul,Function.comp_apply,scaled]
  rw [show θ x * (-k * weight k (Heat.Weighted.Z x)) = -k * (θ x * weight k (Heat.Weighted.Z x)) by ring]

lemma orthogonal : gradient θ x ⬝ᵥ gradient Heat.Weighted.Z x = 0 := by
  rw [h.grad hx,z_grad]
  simp

lemma scaled_lap (k : ℝ) : laplacian (scaled k θ) x = k^2 * scaled k θ x := by
  have hw : ContDiffAt ℝ 2 (weight k ∘ Heat.Weighted.Z) x := by unfold weight Heat.Weighted.Z;fun_prop
  refine (Heat.Weighted.lap_mul (h.ana _ hx).contDiffAt hw).trans ?_
  rw [weight_grad,weight_lap,h.harmonic hx,dotProduct_smul,orthogonal h hx,smul_zero,scaled]
  ring

lemma scaled_norm (k : ℝ) : gradient (scaled k θ) x ⬝ᵥ gradient (scaled k θ) x =
    exp (-2 * level k x) + k^2*(scaled k θ x)^2 := by
  rw [level_exp (h.away _ hx),scaled_grad h hx,add_dotProduct,dotProduct_add,dotProduct_add]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,h.norm hx,unit_Z,
    dotProduct_comm (gradient Heat.Weighted.Z x) (gradient θ x),orthogonal h hx]
  ring

lemma product (k : ℝ) : gradient (scaled k θ) x ⬝ᵥ gradient (level k) x =
    -(k^2)*scaled k θ x := by
  have hr := h.away _ hx
  rw [scaled_grad h hx,level_grad hr,add_dotProduct,dotProduct_add,dotProduct_add]
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul,
    dotProduct_comm (gradient Heat.Weighted.Z x) (gradient r x),radial_Z hr,
    dotProduct_comm (gradient θ x) (gradient r x),h.perpendicular hx,orthogonal h hx,unit_Z]
  ring

lemma independent (k : ℝ) : regular (scaled k θ) (level k) x := by
  have hr := h.away _ hx
  have hn : gradient (scaled k θ) x ≠ 0 := by
    intro hh
    have he := scaled_norm h hx k
    rw [hh,zero_dotProduct] at he
    exact (by positivity : 0 < exp (-2*level k x) + k^2*scaled k θ x^2).ne he
  intro he
  obtain ⟨v,hv⟩ := Heat.Helmholtz.parallel he hn
  have hg := level_radial hr k
  rw [hv,dotProduct_smul,scaled_grad h hx,dotProduct_add,dotProduct_smul,dotProduct_smul,
    radial_Z hr,h.perpendicular hx,smul_zero,smul_zero,zero_add,smul_zero] at hg
  exact (inv_pos.mpr hr).ne hg

end Helix
end Translation
end Transnormal
end Heat.Flows
