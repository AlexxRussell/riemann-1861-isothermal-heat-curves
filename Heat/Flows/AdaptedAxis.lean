module

public import Heat.Flows.AdaptedLeaf

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
open Developable Developable.Principal

/-- The ruling vector expressed over the original field. -/
def axis (E : Triad K) (y r : K) : Vec K := E.d+y • E.t+(-r) • E.r

def offset (S : Frame K) (u A B : K) := u*A*B/S.B

/-- An unnormalised vector is parallel up to scale, and its components
are invariant along the original fibre. -/
def Fixed (U : Space K) (T : Derivation ℤ K K) (v : Vec K) : Prop :=
  (∀ i, T (v i) = 0) ∧ ∀ i j k, v j*U.dir i (v k) = v k*U.dir i (v j)

lemma fixed_of_constant {U : Space K} {T : Derivation ℤ K K} {v : Vec K} {c : K}
    (hc : c ≠ 0) (ht : T c = 0) (hd : ∀ i j, U.dir i ((c • v) j) = 0)
    (kill : ∀ x, (∀ i, U.dir i x = 0) → T x = 0) : Fixed U T v := by
  constructor
  · intro j
    have hi := kill ((c • v) j) (fun i => hd i j)
    rw [Pi.smul_apply,smul_eq_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul,ht,
      mul_zero,add_zero] at hi
    exact (mul_eq_zero.mp hi).resolve_left hc
  intro i j k
  have h₁ := hd i j
  have h₂ := hd i k
  simp only [Pi.smul_apply,smul_eq_mul,Derivation.leibniz] at h₁ h₂
  apply mul_left_cancel₀ hc
  linear_combination v j*h₂ - v k*h₁

end Shear
end Moving
end Heat.Flows
