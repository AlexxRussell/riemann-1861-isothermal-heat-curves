module

public import Heat.Flows.ShearActionMixed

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

omit ho in
lemma coefficients (hx : o ∈ B) {q i : Labels → ℝ}
    (he : ∀ᶠ y in 𝓝 o, q (pair r s y)*speed s y+i (pair r s y)*speed r y = 0) :
    q (pair r s o) = 0 ∧ i (pair r s o) = 0 := by
  obtain ⟨U,hu,_,hx',hh⟩ := neighborhood_ball ((h.dom.eventually_mem hx).and he)
  have hU : U ⊆ B := fun _ hy => (hh _ hy).1
  obtain ⟨y,hy,hne⟩ := Vertical.different h hU hu hx'
  have hb := (on_arc hy).1
  have hp := pair_eq_iff.mpr (on_arc hy).2
  have hw : speed r y = speed r o := by
    change gram r s y 0 = gram r s o 0
    rw [(Vertical.line h (hU hb)).1,(Vertical.line h hx).1,hp]
    simp [Split.last]
  have hm := (hh _ hb).2
  rw [hp,hw] at hm
  have hz := he.self_of_nhds
  have ht : q (pair r s o) * (speed s y - speed s o) = 0 := by
    linear_combination hm - hz
  have ha := (mul_eq_zero.mp ht).resolve_right (sub_ne_zero.mpr hne)
  rw [ha,zero_mul,zero_add] at hz
  exact ⟨ha,(mul_eq_zero.mp hz).resolve_right (dot_ne (Vertical.first_ne h hx))⟩

end Projects
end Spatial
end Moving
end Heat.Flows
