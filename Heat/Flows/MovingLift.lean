module

public import Heat.Flows.MovingGerms

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s p d q c f : Scalar}

def speed (f : Scalar) : Scalar := fun x => gradient f x ⬝ᵥ gradient f x

lemma speed_analytic (hf : AnalyticAt ℝ f o) : AnalyticAt ℝ (speed f) o :=
  anaDot (anaGrad hf) (anaGrad hf)

lemma speed_germ (hf : AnalyticAt ℝ f o) :
    (space o).speed (germ hf) = germ (speed_analytic hf) := by
  rw [Space.speed,dot,Null.dot_germ]
  rfl

lemma scale (hr : AnalyticAt ℝ r o) (hn : gradient r o ≠ 0) :
    ∃ H : Frac o, H^2 * (space o).speed (germ hr) = 1 := by
  have hp : 0 < speed r o := dot_pos hn
  have hs := speed_analytic hr
  have ht := anaSqrt hs hp.ne'
  have he : germ ht ^ 2 = germ hs := by
    rw [sq,germ_mul,germ_eq]
    filter_upwards [hs.continuousAt.eventually (lt_mem_nhds hp)] with x hx
    exact Real.mul_self_sqrt (le_of_lt hx)
  refine ⟨(germ ht)⁻¹,?_⟩
  rw [inv_pow,he,speed_germ,inv_mul_cancel₀ (germ_ne hs hp.ne')]

lemma basic (hr : AnalyticAt ℝ r o) (hs : AnalyticAt ℝ s o) (hf : AnalyticAt ℝ f o)
    (hb : ∀ᶠ x in 𝓝 o, Z r s f x = 0) :
    (space o).fibre (germ hr) (germ hs) (germ hf) = 0 := by
  rw [fibre,Null.tangent_germ,germ_zero]
  exact hb

end Spatial

end Moving
end Heat.Flows
