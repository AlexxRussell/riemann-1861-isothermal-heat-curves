module

public import Heat.Flows.SheetBound

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace TwoSheet
open Heat.Helmholtz.Fiber.Order Heat.Flows.Bivariate

variable {p : Labels} {f g : germs p}

open FiniteHeat Thermal Heat.Helmholtz Heat.Helmholtz.Fiber
variable {B : Set Point} {a b : Scalar} {E : Point → Point → Prop} {x y : Point} {ho : IsOpen B}

open Snapshot Fixed Quadratic
variable {I : Set ℝ} {F G : Scalar}

open Polynomial

/-- If every stable spatial profile is harmonic, all directional time
traces have rank at most one. -/
theorem active (h : Chart B a b) (hx : x ∈ B)
    (hi : IsOpen I) (hj : IsPreconnected I) (ht : I.Nonempty)
    (hr : ∀ v, direction a b x v → small B (fibres a b) I x v 3)
    (hb : ¬ B₁ B (fibres a b) I a b x) :
    ∃ v, generator h.dom (fibres a b) v ≠ 0 := by
  obtain ⟨t,ht⟩ := ht
  obtain ⟨P,_,hd,_,hm⟩ := low_rank h hx hi hj ht hr hb
  by_contra! hh
  have ha : annihilates B (fibres a b) I x Polynomial.X := by
    intro u hu s hs
    have he : view B (laplacian (u s)) = 0 := by
      have he' := Fields.generator_at (ho := h.dom) (hi := hi) hu ⟨s,hs⟩
      rw [hh] at he'
      exact congrArg Subtype.val he'.symm
    have hg : laplacian (u s) =ᶠ[𝓝 x] fun _ => 0 :=
      (h.dom.eventually_mem hx).mono fun y hy => congrFun he ⟨y,hy⟩
    have hz := grad_congr hg
    simp [applied,Finset.sum_range_succ,timeLap,hz]
    funext i
    simp [gradient,coordinate]

  have he := natDegree_le_of_dvd (hm Polynomial.X ha) X_ne_zero
  rw [natDegree_X] at he
  omega

end TwoSheet
end Heat.Flows
