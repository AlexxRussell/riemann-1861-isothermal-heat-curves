module

public import Heat.Flows.UnitNormalDepends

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

lemma independence (a b x y : Point) (hr : a ⨯₃ b ≠ 0) (hf : x ⨯₃ y ≠ 0)
    (hx : x ⬝ᵥ a ⨯₃ b = 0) (hy : y ⬝ᵥ a ⨯₃ b = 0) :
    (a ⬝ᵥ x)*(b ⬝ᵥ y)-(a ⬝ᵥ y)*(b ⬝ᵥ x) ≠ 0 := by
  have hc : (x ⨯₃ y) ⨯₃ (a ⨯₃ b) = 0 := by
    rw [cross_cross_eq_smul_sub_smul,hx,hy,zero_smul,zero_smul,sub_zero]
  obtain ⟨k,hk⟩ := parallel hc hf
  have hn : k ≠ 0 := fun he => hr (by rw [hk,he,zero_smul])
  rw [← cross_dot_cross,hk,smul_dotProduct,smul_eq_mul]
  exact mul_ne_zero hn (dot_ne hf)

lemma determinant (hr : AnalyticAt ℝ r o) (hs : AnalyticAt ℝ s o)
    (hf : AnalyticAt ℝ f o) (hg : AnalyticAt ℝ g o)
    (h : regular r s o) (k : regular f g o)
    (hx : Z r s f o = 0) (hy : Z r s g o = 0) :
    (space o).determinant (germ hr) (germ hs) (germ hf) (germ hg) ≠ 0 := by
  rw [Z_scalar _ _ hf.differentiableAt] at hx
  rw [Z_scalar _ _ hg.differentiableAt] at hy
  simp only [Space.determinant,dot,Null.dot_germ,germ_mul,Null.germ_sub]
  exact germ_ne _ (independence _ _ _ _ h k hx hy)

lemma perp_speed (hr : AnalyticAt ℝ r o) (hs : AnalyticAt ℝ s o)
    (h : Depends r (speed r) o) (ho : ∀ᶠ x in 𝓝 o, gradient r x ⬝ᵥ gradient s x = 0) :
    (space o).grad (germ hs) ⬝ᵥ (space o).grad ((space o).speed (germ hr)) = 0 := by
  rw [speed_germ]
  apply perpendicular
  filter_upwards [ho,h.near] with x hx hy
  rw [dotProduct_comm,← D_grad _ hy.ana]
  exact hy.perp.self_of_nhds _ hx

end Spatial

end Moving
end Heat.Flows
