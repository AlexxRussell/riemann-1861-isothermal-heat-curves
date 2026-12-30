module

public import Heat.Flows.ShearSpatialReal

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

variable {A : Labels → Point} {W V : Labels → Labels}

namespace Vertical
variable (h : LineChart B r s A vertical W V)
include h

lemma first_ne (hx : o ∈ B) : gradient r o ≠ 0 := fun e =>
  h.reg _ hx (by rw [e]; simp)

lemma second_ne (hx : o ∈ B) : gradient s o ≠ 0 := fun e =>
  h.reg _ hx (by rw [e]; simp)

theorem marked (ho : ∀ y ∈ B, gradient r y ⬝ᵥ gradient s y = 0) (hc : IsPreconnected B)
    (hx : o ∈ B) (hm : Snapshot.Marked B r s o) :
    Depends r (speed r) o ∨ ∃ v, Projects B r s v := by
  have hr := h.first _ hx
  have hs := h.second _ hx
  obtain ⟨x,ht,hj⟩ := cyclic_germ h.first h.second hx (h.reg _ hx) hm
  obtain ⟨H,hH⟩ := scale hr (first_ne h hx)
  have hz : (space o).speed (germ hs) ≠ 0 := by
    rw [speed_germ]
    exact germ_ne _ (dot_ne (second_ne h hx))
  have tr : (space o).fibre (germ hr) (germ hs) ((space o).speed (germ hr)) = 0 := by
    rw [speed_germ]
    exact horizontal hr hs (first_basic h hx)
  have tp : (space o).fibre (germ hr) (germ hs) ((space o).lap (germ hr)) = 0 := by
    rw [laplacian_germ]
    exact horizontal hr hs (radial_basic h ho hx)
  rcases (space o).alternatives (Shear.Proportion.real o)
    (perpendicular hr hs ((h.dom.eventually_mem hx).mono ho)) hH hz (transverse_lap h hx)
    tr (variable_speed h hx) tp (horizontal hr hs (intercept_basic h hx 1))
    (horizontal hr hs (slope_basic h hx 1)) ht hj with hp|⟨v,hv,ha,hb,ht⟩
  · rw [speed_germ] at hp
    exact .inl (depends hr (speed_analytic hr) (first_ne h hx) hp)
  exact .inr (projects h.dom hc hx h.first h.second h.reg hv ha hb ht)

end Vertical

end Spatial

end Moving
end Heat.Flows
