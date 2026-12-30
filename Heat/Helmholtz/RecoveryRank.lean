module

public import Heat.Helmholtz.RecoveryMetric

@[expose] public section

/-! Injectivity of the two differentiated Gram relations on horizontal trace-free Hessians. The determinant is the negative binary resultant. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

variable {p : Point} {I : Ideal (germs p)} {a b c d f g h u v t : germs p}
  {A B V : Vec p} {m n k : ℕ}


lemma horizontal {R : Type*} [CommRing R] {c d u v t x y z r s w : R}
    (hr : IsUnit (c^2-4*c*d*v+4*d^2*u))
    (h₁ : t*x - 2*(d+t*v)*y + (c+t*u)*z = 0)
    (h₂ : t*r - 2*(d+t*v)*s + (c+t*u)*w = 0)
    (h₃ : x - u*s = 0) (h₄ : y - u*w = 0)
    (h₅ : r + y - 2*v*s = 0) (h₆ : s + z - 2*v*w = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ r = 0 ∧ s = 0 ∧ w = 0 := by
  have he : -c*s + 2*(c*v-d*u)*w = 0 := by
    linear_combination h₁ - t*h₃ + 2*(d+t*v)*h₄ - (c+t*u)*h₆
  have hs : -2*d*s + c*w = 0 := by
    linear_combination h₂ - t*h₅ + t*h₄
  have hw : w = 0 := hr.mul_left_cancel (by linear_combination -2*d*he + c*hs)
  have hx : s = 0 := hr.mul_left_cancel (by linear_combination -c*he + 2*(c*v-d*u)*hs)
  simp only [hw,hx,mul_zero,sub_zero,zero_add] at h₃ h₄ h₅ h₆
  exact ⟨h₃,h₄,h₆,by simpa [h₄] using h₅,hx,hw⟩

structure Frame (A B : Vec p) (c d u v t : germs p) : Prop where
  regular : IsUnit ((A ⨯₃ B) ⬝ᵥ (A ⨯₃ B))
  first : A ⬝ᵥ A = c+t*u
  mixed : A ⬝ᵥ B = d+t*v
  last : B ⬝ᵥ B = t
  resultant : IsUnit (c^2-4*c*d*v+4*d^2*u)

def Stable (I : Ideal (germs p)) (V : Vec p) := ∀ f ∈ I, walk V f ∈ I

lemma Stable.vertical (hs : Stable I V) (hf : f ∈ jet I 1) (X : Vec p) : H f V X ∈ I := by
  rw [H_sum]
  exact Ideal.sum_mem _ fun i _ => I.mul_mem_right _ (hs _ (lower_grad hf i))

end Heat.Helmholtz.Recovery
