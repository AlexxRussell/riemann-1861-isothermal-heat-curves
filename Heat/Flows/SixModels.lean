module

public import Heat.Flows.SixSolution
public import Heat.Flows.Cylinders

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic
open Six FiniteHeat Thermal

variable {B : Set Point} {a b p q : ℝ} {I : Set ℝ} {s : ℝ}
    {E : Point → Point → Prop} {w : ℝ → Scalar}

namespace D

def pencil6 (p q : ℝ) : Pencil :=
  ⟨p*(p+1),p*q,q*(q+1),0,0,0,2*(1-p),2*(1-q)⟩

theorem pencil6_chart (ho : IsOpen B) (hp : p ≠ 0) (hq : q ≠ 0)
    (hr : ∀ z ∈ B, regular (x p) (y q) z) : (pencil6 p q).Chart B (x p) (y q) := by
  refine ⟨ho,fun _ _ => (x_data p).analytic _,fun _ _ => (y_data q).analytic _,hr,?_,
    fun _ hU hu _ hz => (ranks hu hz hp hq (hr _ (hU hz))).1⟩
  intro z _
  refine ⟨4*z 2^2,?_,?_⟩
  · rw [gr]
    apply three_coords <;>
      simp only [Pencil.metric,Pencil.axis,pencil6,pair,Matrix.cons_val,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  simp only [drift,Pencil.drift,pair,pencil6,(x_data p).lap,(y_data q).lap,Pi.zero_apply,
    smul_zero,add_zero]

theorem pencil6_regular :
    (pencil6 p q).regular ↔ p ≠ 0 ∧ q ≠ 0 ∧ p+1 ≠ 0 ∧ q+1 ≠ 0 ∧
      p+q ≠ 0 ∧ 1+p+q ≠ 0 := by
  unfold Pencil.regular pencil6
  dsimp
  rw [show p*(p+1)*(q*(q+1))-(p*q)^2 = p*q*(1+p+q) by ring,
    show p*(p+1)+2*(p*q)+q*(q+1) = (p+q)*(1+p+q) by ring]
  simp only [mul_ne_zero_iff]
  tauto

end D
namespace Q

def pencil6 (a b : ℝ) : Pencil :=
  ⟨a,0,b,4*a^2,4*a*b,4*b^2,2,2⟩

theorem pencil6_chart (ho : IsOpen B) (ha : a ≠ 0)
    (hr : ∀ z ∈ B, regular (x a) (y b) z) : (pencil6 a b).Chart B (x a) (y b) := by
  refine ⟨ho,fun _ _ => (x_data a).analytic _,fun _ _ => (y_data b).analytic _,hr,?_,
    fun _ hU hu _ hz => (ranks (b := b) hu hz ha (hr _ (hU hz))).1⟩
  intro z _
  refine ⟨-8*z 2,?_,?_⟩
  · rw [gr]
    apply three_coords <;>
      simp only [Pencil.metric,Pencil.axis,pencil6,pair,Matrix.cons_val,
        Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring
  simp only [drift,Pencil.drift,pair,pencil6,(x_data a).lap,(y_data b).lap,Pi.zero_apply,
    smul_zero,add_zero]

theorem pencil6_regular : (pencil6 a b).regular ↔ a ≠ 0 ∧ b ≠ 0 ∧ a+b ≠ 0 := by
  simp only [Pencil.regular,pencil6,mul_zero,add_zero,ne_eq,zero_pow (by decide : (2:ℕ) ≠ 0),
    sub_zero]
  simp only [mul_eq_zero]
  tauto

end Q

end Quadratic
end Heat.Flows
