module

public import Heat.Flows.SharpRows

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Sharp
open Quadratic FiniteHeat

variable {a b c : ℝ} {x p d w : Point} {B : Set Point} {I : Set ℝ}
    {f g : Scalar} {E : Point → Point → Prop} {s : ℝ}


abbrev Params := Point × Point

def sample (g : Point → Labels) : Fin 6 → ℝ :=
  ![g ![1,1,0] 0,g ![1,-1,0] 0,g ![1,1,0] 1,
    g ![0,1,1] 0,g ![0,-1,1] 0,g ![1,0,1] 1]

def six (a b c : ℝ) : Params →ₗ[ℝ] Fin 6 → ℝ where
  toFun v := sample (rows (X a b) (Y c) v.1 v.2)
  map_add' := by
    intro v z
    funext i
    rw [rows_formula,rows_formula,rows_formula]
    fin_cases i <;> simp [sample,pair,evaluate,lhs,rhs] <;> ring
  map_smul' := by
    intro t v
    funext i
    rw [rows_formula,rows_formula]
    fin_cases i <;> simp [sample,pair,evaluate,lhs,rhs] <;> ring

theorem six_inj (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    Function.Injective (six a b c) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨d,w⟩ hv
  change sample (rows (X a b) (Y c) d w) = 0 at hv
  rw [rows_formula] at hv
  have hx := congrFun hv 0
  have hy := congrFun hv 1
  have hz := congrFun hv 2
  have hu := congrFun hv 3
  have ht := congrFun hv 4
  have hs := congrFun hv 5
  simp [sample,pair,evaluate,lhs,rhs,ha,hb,hc] at hx hy hz hu ht hs
  have h₁ : w 0 = 0 := by
    apply (mul_eq_zero.mp (show b * w 0 = 0 by linarith)).resolve_left hb
  rw [h₁] at hx hz
  have hw : w 1 = 0 := by
    have hd : d 2 = w 1 := by
      apply sub_eq_zero.mp
      apply (mul_eq_zero.mp (show c * (d 2-w 1) = 0 by linarith)).resolve_left hc
    rw [hd] at hx
    apply (mul_eq_zero.mp (show a * w 1 = 0 by linarith)).resolve_left ha
  have hd : d 2 = 0 := by
    rw [hw] at hx
    apply (mul_eq_zero.mp (show b * d 2 = 0 by linarith)).resolve_left hb
  rw [hw] at hu ht
  have hk : w 2 = 0 := by
    apply (mul_eq_zero.mp (show a * w 2 = 0 by linarith)).resolve_left ha
  rw [hk] at hu
  rw [h₁,hk] at hs
  have he : d 0 = 0 := by
    apply (mul_eq_zero.mp (show a * d 0 = 0 by linarith)).resolve_left ha
  exact Prod.ext (three_coords he (by change d 1 = 0; linarith) hd)
    (three_coords h₁ hw hk)

end Sharp
end Heat.Flows
