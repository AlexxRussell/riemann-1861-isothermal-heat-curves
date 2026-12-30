module

public import Heat.Flows.ShearActionCoefficients

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (germ germ_eq germ_ne germ_zero germ_add germ_mul Frac)
variable {o : Point} {r s f g q c : Scalar} {B U : Set Point} {I : Set ℝ} {u : ℝ → Scalar}

open Transnormal
namespace Projects
variable {A : Labels → Point} {W V : Labels → Labels} {v : Point}

variable (h : LineChart B r s A vertical W V)
    (ho : ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = 0)
include h ho

theorem separate (hv : Projects B r s v) (hx : o ∈ B) :
    Heat.Helmholtz.tangent r (D v r) o = 0 ∧ Heat.Helmholtz.tangent s (D v s) o = 0 := by
  obtain ⟨p,q,hr⟩ := profiles h hx (anaD (h.first _ hx) v) (hv.action r h.first basic₁)
  obtain ⟨i,j,hs⟩ := profiles h hx (anaD (h.second _ hx) v) (hv.action s h.second basic₂)
  have he : ∀ᶠ y in 𝓝 o, q (pair r s y)*speed s y+i (pair r s y)*speed r y = 0 := by
    filter_upwards [h.dom.eventually_mem hx,hr,hs] with y hy ha hb
    exact mixed h ho hy ha hb
  obtain ⟨hq,hi⟩ := coefficients h hx he
  simp only [Heat.Helmholtz.tangent,hr.self_of_nhds,hs.self_of_nhds,hq,hi,
    zero_smul,zero_add,add_zero,map_smul,cross_self,smul_zero,and_self]

end Projects
end Spatial
end Moving
end Heat.Flows
