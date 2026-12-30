module

public import Heat.Flows.RootOne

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

def swapR (p : ℝ) := mix (D.x p) (D.y (-1)) 0 1 0
def swapH (p : ℝ) := mix (D.x p) (D.y (-1)) 2 (p+1) 0

lemma swapped (p : ℝ) : Model (swapR p) (swapH p) 4 8 cross (base (K p) 8 0 0) := by
  have hx := D.x_data p
  have hy := D.y_data (-1)
  refine ⟨mixed_data hx hy 0 1 0 4 (by ring),mixed_data hx hy 2 (p+1) 0 8 (by ring),?_⟩
  intro z
  refine ⟨gram (swapR p) (swapH p) z 1,?_⟩
  unfold swapR swapH
  rw [mixed_gram hx hy,D.gr]
  apply three_coords <;>
    simp only [gramAction,LinearMap.coe_mk,AddHom.coe_mk,base,cross,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,pair,mix,Matrix.cons_val,Pi.zero_apply,K] <;> ring

def sumR (p : ℝ) := mix (D.x p) (D.y (-p)) 1 1 0
def sumH (p : ℝ) := mix (D.x p) (D.y (-p)) (1-p⁻¹) (1+p⁻¹) 0

set_option maxHeartbeats 680000 in
lemma opposite (hp : p ≠ 0) :
    Model (sumR p) (sumH p) 4 8 cross (base (K p⁻¹) 8 0 0) := by
  have hx := D.x_data p
  have hy := D.y_data (-p)
  refine ⟨mixed_data hx hy 1 1 0 4 (by ring),
    mixed_data hx hy (1-p⁻¹) (1+p⁻¹) 0 8 (by field_simp;ring),?_⟩
  intro z
  refine ⟨gram (sumR p) (sumH p) z 1,?_⟩
  unfold sumR sumH
  rw [mixed_gram hx hy,D.gr]
  apply three_coords <;>
    simp only [gramAction,LinearMap.coe_mk,AddHom.coe_mk,base,cross,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,pair,mix,Matrix.cons_val,Pi.zero_apply,K] <;>
      field_simp <;> ring

end One

/-- With two common directions the second variable is twice a squared
radius. Otherwise only the first radial heat is infinite dimensional. -/
def branches (B : Set Point) (I : Set ℝ) (u : ℝ → Scalar) (f g : Scalar)
    (k s : ℝ) (z : Point) : Prop :=
  if k = 0 then Sums B I u f g radius (fun y => 8*y) 4 8 s (f z)
  else ∃ M N W, HeatOn (f '' B) I radius 4 W ∧
    ∀ t ∈ I, ∀ x ∈ B, u t x = W t (f x) + quadratic s 8 k 8 0 M N t (f x) +
      sq (linear s 8 8 M N t) N (g x)

theorem common {z : Point} (hm : Model f g 4 8 cross (base k 8 0 0))
    (ho : IsOpen B) (hc : Convex ℝ B) (hz : z ∈ B) (hr : ∀ z ∈ B, regular f g z)
    (hv : ∀ x ∈ B, globalRank f g B x = 2) (he : Six.Pencil.Fits B f g E)
    (hi : IsOpen I) (hj : IsPreconnected I) (hs : s ∈ I) :
    solves B E I u ↔ branches B I u f g k s z := by
  unfold branches
  split_ifs with hk
  · subst k
    have hh : base 0 8 0 0 = diagonals radius (fun y => 8*y) := by
      funext y
      simp [base,diagonals,radius]
    rw [hh] at hm
    exact sums hm ho hc hr hv he hi hj hs (mem_image_of_mem _ hz)
  exact physical hm hk ho hc ⟨z,hz⟩ hr hv he hi hj hs (quadratic_lift _ _ _ _ _)

end Root
end Split
end Heat.Flows
