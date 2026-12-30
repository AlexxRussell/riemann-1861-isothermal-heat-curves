module

public import Heat.Flows.UnitNormalIsoparametric
public import Heat.Flows.MovingChart
public import Heat.Helmholtz.Support

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

open Focal

namespace Spatial
open Heat.Helmholtz
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar}

lemma perpendicular (hr : AnalyticAt ℝ r o) (hf : AnalyticAt ℝ f o)
    (hh : ∀ᶠ x in 𝓝 o, gradient r x ⬝ᵥ gradient f x = 0) :
    (space o).grad (germ hr) ⬝ᵥ (space o).grad (germ hf) = 0 := by
  rw [dot,Null.dot_germ,germ_zero]
  exact hh

lemma depends (hr : AnalyticAt ℝ r o) (hf : AnalyticAt ℝ f o) (hn : gradient r o ≠ 0)
    (hp : ∃ v : Frac o, (space o).grad (germ hf) = v • (space o).grad (germ hr)) :
    Depends r f o := by
  obtain ⟨v,hv⟩ := hp
  have he : Null.G (germ hr) (germ hr) * Null.G (germ hf) (germ hf) =
      Null.G (germ hr) (germ hf) * Null.G (germ hf) (germ hr) := by
    rw [← dot,← dot,← dot,← dot,hv]
    simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
    ring
  simp only [Null.dot_germ,germ_mul,germ_eq] at he
  refine ⟨hf,?_⟩
  filter_upwards [he,hf.eventually_analyticAt,(anaGrad hr).continuousAt.eventually_ne hn]
    with x hx hx' hn'
  have hc : gradient r x ⨯₃ gradient f x = 0 := by
    apply dotProduct_self_eq_zero.mp
    rw [cross_dot_cross]
    exact sub_eq_zero.mpr hx
  obtain ⟨a,ha⟩ := parallel hc hn'
  intro u hu
  rw [D_grad _ hx',ha,smul_dotProduct,hu,smul_zero]

lemma real (x y : Frac o) (he : x^2+y^2 = 0) : x = 0 ∧ y = 0 := by
  by_contra hn
  exact Null.sum_sq_ne (not_and_or.mp hn) he

end Spatial

end Moving
end Heat.Flows
