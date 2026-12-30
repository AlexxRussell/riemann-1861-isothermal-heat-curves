module

public import Heat.Flows.SplitCylinders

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

variable {h l : Scalar} {m n p q j : ℝ}


namespace Offset

def sphere (k : ℝ) := mix (S.x k) S.y 1 1 (k^2)
def cylinder (k : ℝ) := mix (S.x k) S.y 0 1 0

theorem formula (k : ℝ) (x : Point) :
    sphere k x = x 0^2+(x 1+k)^2+x 2^2 ∧ cylinder k x = x 1^2+x 2^2 := by
  unfold sphere cylinder mix S.x S.y
  constructor <;> ring

lemma model (k : ℝ) :
    Model (sphere k) (cylinder k) 6 4 cross (diagonals radius radius) := by
  have hx := S.x_data k
  have hy := S.y_data
  refine ⟨mixed_data hx hy 1 1 _ 6 (by ring),mixed_data hx hy 0 1 0 4 (by ring),?_⟩
  intro z
  refine ⟨gram (sphere k) (cylinder k) z 1,?_⟩
  unfold sphere cylinder
  rw [mixed_gram hx hy,S.gr]
  apply three_coords <;>
    simp only [gramAction,LinearMap.coe_mk,AddHom.coe_mk,diagonals,radius,cross,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,pair,mix,Matrix.cons_val] <;> ring

/-- A three-dimensional radial heat added to an independent
two-dimensional radial heat for the off-centre cylinder. -/
theorem classification {r : ℝ} (hk : k ≠ 0) (ho : IsOpen B) (hc : Convex ℝ B)
    (hr : ∀ z ∈ B, regular (S.x k) S.y z)
    (he : Six.Pencil.Fits B (S.x k) S.y E) (hi : IsOpen I) (hj : IsPreconnected I)
    (hs : s ∈ I) (hx : r ∈ sphere k '' B) :
    solves B E I u ↔ Sums B I u (sphere k) (cylinder k) radius radius 6 4 s r := by
  obtain ⟨h₁,h₂,h₃⟩ := rebase (S.x_data k) S.y_data hr
    (fun _ hz => (S.ranks ho hz hk (hr _ hz)).2) he (k^2) 0
    (show (1:ℝ)*1-1*0 ≠ 0 by norm_num)
  exact sums (model k) ho hc h₁ h₂ h₃ hi hj hs hx
end Offset

end Split
end Heat.Flows
