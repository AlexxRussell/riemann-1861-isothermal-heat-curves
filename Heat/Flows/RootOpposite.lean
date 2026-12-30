module

public import Heat.Flows.RootPhysical
public import Heat.Flows.RootUnique

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

namespace Root

open FiniteHeat

variable {B : Set Point} {I : Set ℝ} {f g : Scalar} {u : ℝ → Scalar} {E : Point → Point → Prop}
    {a b : ℝ → ℝ} {c d k s : ℝ} {W V : ℝ → ℝ → ℝ}

variable {p q ℓ m : ℝ} {P : Correction} {l : Labels → ℝ}


namespace Opposite

def r (p : ℝ) := mix (Q.x p) (Q.y (-p)) 1 1 0
def h (p : ℝ) := mix (Q.x p) (Q.y (-p)) 1 (-1) 0

theorem formula (p : ℝ) (z : Point) :
    r p z = z 0^2+z 1^2 ∧ h p z = Q.x p z - Q.y (-p) z := by
  unfold r h mix Q.x Q.y
  constructor <;> ring

lemma model (p : ℝ) : Model (r p) (h p) 4 0 cross (base 4 0 (16*p^2) 0) := by
  have hx := Q.x_data p
  have hy := Q.y_data (-p)
  refine ⟨mixed_data hx hy 1 1 0 4 (by ring),mixed_data hx hy 1 (-1) 0 0 (by ring),?_⟩
  intro z
  refine ⟨gram (r p) (h p) z 1,?_⟩
  unfold r h
  rw [mixed_gram hx hy,Q.gr]
  apply three_coords <;>
    simp only [gramAction,LinearMap.coe_mk,AddHom.coe_mk,base,cross,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,pair,mix,Matrix.cons_val,Pi.zero_apply] <;> ring

/-- The two transverse terms are both stationary for opposite shifts. -/
theorem classification (hp : p ≠ 0) (ho : IsOpen B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (hr : ∀ z ∈ B, regular (Q.x p) (Q.y (-p)) z)
    (he : Six.Pencil.Fits B (Q.x p) (Q.y (-p)) E)
    (hi : IsOpen I) (hj : IsConnected I) :
    solves B E I u ↔ ∃ M N W, HeatOn (r p '' B) I radius 4 W ∧
      ∀ t ∈ I, ∀ z ∈ B, u t z = W t (r p z) + M*h p z +
        N*(h p z^2-r p z^2/2-8*p^2*r p z) := by
  obtain ⟨h₁,h₂,h₃⟩ := rebase (Q.x_data p) (Q.y_data (-p)) hr
    (fun _ hz => (Q.ranks ho hz hp (hr _ hz)).2) he 0 0
    (show (1:ℝ)*(-1)-1*1 ≠ 0 by norm_num)
  obtain ⟨s,hs⟩ := hj.nonempty
  rw [physical (model p) (by norm_num) ho hc hn h₁ h₂ h₃ hi hj.isPreconnected hs
    (harmonic_lift _ _)]
  apply exists_congr
  intro M
  apply exists_congr
  intro N
  apply exists_congr
  intro W
  apply and_congr_right
  intro _
  congr! 5
  unfold harmonic sq linear speed
  ring
end Opposite

end Root
end Split
end Heat.Flows
