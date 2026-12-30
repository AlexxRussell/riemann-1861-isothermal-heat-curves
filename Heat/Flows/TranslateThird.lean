module

public import Heat.Flows.TranslateSpanning
public import Heat.Flows.TransWave

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace Translation
variable {l m n z : ℝ → ℝ} {k d μ α β γ δ : ℝ} {v w : Coeff 4}

variable {hd : d ≠ 0} {hk : k ≠ 0}

lemma third_solution (hd : d ≠ 0) (hk : k ≠ 0) (a b : Scalar) (v : Coeff 4) (t : ℝ) (x : Point) :
    solution (third d k hd hk) a b v t x = v 0 + v 1*a x + b x*v 2 +
      v 3 * exp (4*k^2*t) * b x * exp (-2*k*a x) := by
  simp [solution,slice,form,evolve,third,shape]
  ring

lemma third_det (hd : d ≠ 0) (hk : k ≠ 0) (v : Coeff 4) (s y t r : ℝ) :
    determinant (third d k hd hk) v s y t r =
      v 3*(v 1 + 2*k*y*v 2)*shape k s*(exp (4*k^2*r)-exp (4*k^2*t)) := by
  simp only [determinant,xSlope,ySlope,third,evolve,cons_val,shape_diff,zero_mul,exp_zero]
  ring

theorem third_spans (h : Chart (third d k hd hk) B a b) (hc : IsConnected B)
    (hi : IsOpen I) (ht : I.Nonempty) (hx : x ∈ B) (v : Coeff 4) :
    Spanning (solution (third d k hd hk) a b v) I x ↔
      v 3 ≠ 0 ∧ v 1 + 2*k*b x*v 2 ≠ 0 := by
  rw [spans_iff h hc hi hx]
  constructor
  · rintro ⟨t,_,r,_,he⟩
    rw [third_det] at he
    simp only [ne_eq,mul_eq_zero,not_or] at he
    exact he.1.1
  rintro ⟨h₁,h₂⟩
  obtain ⟨t,hu,r,hr,hn⟩ := two_times hi ht
  refine ⟨t,hu,r,hr,?_⟩
  rw [third_det]
  have hp : 4*k^2 ≠ 0 := by positivity
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₁ h₂) (exp_ne_zero _))
    (sub_ne_zero.mpr fun e => hn (mul_left_cancel₀ hp (Real.exp_injective e)).symm)

def thirdWitness : Coeff 4 := ![0,1,0,1]

theorem third_system (h : Chart (third d k hd hk) B a b) (hc : IsConnected B)
    (hi : IsOpen I) (ht : I.Nonempty) :
    Snapshot.System B I a b (solution (third d k hd hk) a b thirdWitness) ∧
      ∀ t ∈ I, basicOnFibres a b B (solution (third d k hd hk) a b thirdWitness t) := by
  apply system h hc hi
  intro x hx
  exact (spans_iff h hc hi hx _).mp ((third_spans h hc hi ht hx _).mpr (by simp [thirdWitness]))

theorem third_witness_eq (hd : d ≠ 0) (hk : k ≠ 0) (a b : Scalar) (t : ℝ) (x : Point) :
    solution (third d k hd hk) a b thirdWitness t x =
      a x + exp (4*k^2*t)*b x*exp (-2*k*a x) := by
  simp [third_solution,thirdWitness]

end Translation
end Transnormal
end Heat.Flows
