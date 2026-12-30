module

public import Heat.Flows.ShearActionPullback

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

lemma mixed (hx : o ∈ B) {p q i j : ℝ}
    (hr : gradient (D v r) o = p • gradient r o + q • gradient s o)
    (hs : gradient (D v s) o = i • gradient r o + j • gradient s o) :
    q * speed s o + i * speed r o = 0 := by
  have he := differentiated_orthogonal (h.first _ hx) (h.second _ hx)
    ((h.dom.eventually_mem hx).mono ho) v
  simpa only [hr,hs,add_dotProduct,smul_dotProduct,smul_eq_mul,ho _ hx,
    show gradient s o ⬝ᵥ gradient r o = 0 by rw [dotProduct_comm,ho _ hx],
    mul_zero,zero_add,add_zero,speed] using he

end Projects
end Spatial
end Moving
end Heat.Flows
