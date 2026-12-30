module

public import Heat.Flows.SplitRebase

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Split
open Quadratic Thermal Bivariate
open scoped ContDiff

open FiniteHeat

variable {B : Set Point} {I : Set ℝ} {f g : Scalar} {u : ℝ → Scalar} {E : Point → Point → Prop}
    {a b : ℝ → ℝ} {c d k s : ℝ} {W V : ℝ → ℝ → ℝ}

variable {m n p q j : ℝ}


namespace Sphere

def r (p : ℝ) := mix (D.x p) (D.y (-1-p)) 1 1 0
def h (p : ℝ) := mix (D.x p) (D.y (-1-p)) (1-(1-p)/3) (-(1-p)/3) 0

theorem formula (p : ℝ) (x : Point) :
    r p x = x 0^2+x 1^2+x 2^2 ∧ h p x = D.x p x - (1-p)/3 * r p x := by
  unfold r h mix D.x D.y
  constructor <;> ring

lemma model (p : ℝ) : Model (r p) (h p) 6 0 last (col radius 4) := by
  have hx := D.x_data p
  have hy := D.y_data (-1-p)
  refine ⟨mixed_data hx hy 1 1 0 6 (by ring),
    mixed_data hx hy (1-(1-p)/3) (-(1-p)/3) 0 0 (by ring),?_⟩
  intro z
  refine ⟨gram (r p) (h p) z 2,?_⟩
  apply three_coords
  · unfold r h
    rw [mixed_gram hx hy,D.gr]
    simp only [gramAction,LinearMap.coe_mk,AddHom.coe_mk,col,radius,last,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,pair,mix,Matrix.cons_val]
    ring
  · unfold r h
    rw [mixed_gram hx hy,D.gr]
    simp only [gramAction,LinearMap.coe_mk,AddHom.coe_mk,col,radius,last,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,pair,mix,Matrix.cons_val]
    ring
  simp [last,col]

/-- The rank-one diagonal pencil, including disconnected level sets. -/
theorem classification (hp : p ≠ 0) (hq : -1-p ≠ 0) (ho : IsOpen B) (hc : Convex ℝ B)
    (hr : ∀ z ∈ B, regular (D.x p) (D.y (-1-p)) z)
    (he : Six.Pencil.Fits B (D.x p) (D.y (-1-p)) E) (hi : IsOpen I) :
    solves B E I u ↔ Columns B I u (r p) (h p) radius 6 14 0 := by
  obtain ⟨h₁,h₂,h₃⟩ := rebase (D.x_data p) (D.y_data (-1-p)) hr
    (fun _ hz => (D.ranks ho hz hp hq (hr _ hz)).2) he 0 0
    (show (1:ℝ)*(-(1-p)/3)-1*(1-(1-p)/3) ≠ 0 by ring_nf; norm_num)
  rw [columns (model p) (zero_mul _) ho hc h₁ h₂ h₃ hi]
  norm_num

end Sphere

end Split
end Heat.Flows
