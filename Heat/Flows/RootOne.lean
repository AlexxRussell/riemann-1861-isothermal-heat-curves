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


namespace One

def r (p : ℝ) := mix (D.x (-1)) (D.y p) 1 0 0
def h (p : ℝ) := mix (D.x (-1)) (D.y p) (p+1) 2 0
def K (p : ℝ) := 4*(p^2-1)

theorem formula (p : ℝ) (z : Point) :
    r p z = D.x (-1) z ∧ h p z = (p+1)*D.x (-1) z+2*D.y p z := by
  simp [r,h,mix]

lemma model (p : ℝ) : Model (r p) (h p) 4 8 cross (base (K p) 8 0 0) := by
  have hx := D.x_data (-1)
  have hy := D.y_data p
  refine ⟨mixed_data hx hy 1 0 0 4 (by ring),mixed_data hx hy (p+1) 2 0 8 (by ring),?_⟩
  intro z
  refine ⟨gram (r p) (h p) z 1,?_⟩
  unfold r h
  rw [mixed_gram hx hy,D.gr]
  apply three_coords <;>
    simp only [gramAction,LinearMap.coe_mk,AddHom.coe_mk,base,cross,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,pair,mix,Matrix.cons_val,Pi.zero_apply,K] <;> ring

/-- One common direction. Formula (8) adds exactly two independent
Taylor chains to an arbitrary radial heat on the first projection. -/
theorem classification (hp : p ≠ 0) (hk : p^2 ≠ 1)
    (ho : IsOpen B) (hc : Convex ℝ B) (hn : B.Nonempty)
    (hr : ∀ z ∈ B, regular (D.x (-1)) (D.y p) z)
    (he : Six.Pencil.Fits B (D.x (-1)) (D.y p) E)
    (hi : IsOpen I) (hj : IsPreconnected I) (hs : s ∈ I) :
    solves B E I u ↔ ∃ M N W, HeatOn (r p '' B) I radius 4 W ∧
      ∀ t ∈ I, ∀ z ∈ B, u t z = W t (r p z) + quadratic s 8 (K p) 8 0 M N t (r p z) +
        sq (linear s 8 8 M N t) N (h p z) := by
  obtain ⟨h₁,h₂,h₃⟩ := rebase (D.x_data (-1)) (D.y_data p) hr
    (fun _ hz => (D.ranks ho hz (by norm_num : (-1:ℝ) ≠ 0) hp (hr _ hz)).2) he 0 0
    (show (1:ℝ)*2-0*(p+1) ≠ 0 by norm_num)
  exact physical (model p) (mul_ne_zero (by norm_num) (sub_ne_zero.mpr hk))
    ho hc hn h₁ h₂ h₃ hi hj hs (quadratic_lift _ _ _ _ _)

end One

end Root
end Split
end Heat.Flows
