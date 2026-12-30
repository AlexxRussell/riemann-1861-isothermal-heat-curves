module

public import Heat.Flows.FocalExtension

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

namespace Extension
variable {u : K} [CharZero K] [Fact (¬ IsSquare u)]
open QuadraticAlgebra
local notation "F" => QuadraticAlgebra K u 0

lemma commute (R D : Derivation ℤ K K) (x : F) (hu : R (D u) = D (R u))
    (hr : R (D x.re) = D (R x.re)) (hi : R (D x.im) = D (R x.im)) :
    lift R (lift D x) = lift D (lift R x) := by
  apply QuadraticAlgebra.ext
  · exact hr
  · simp only [imag,map_add,Derivation.leibniz,smul_eq_mul,rate_comm _ _ hu,hi]
    ring

lemma constants (T : Derivation ℤ K K) (ht : T u = 0) {x : F} (hx : lift T x = 0) :
    T x.re = 0 ∧ T x.im = 0 := by
  have h₁ := congrArg QuadraticAlgebra.re hx
  have h₂ := congrArg QuadraticAlgebra.im hx
  rw [imag,im_zero,rate,ht,zero_div,zero_mul,add_zero] at h₂
  exact ⟨h₁,h₂⟩

lemma stable (T L : Derivation ℤ K K) (ht : T u = 0)
    (hl : ∀ y, T y = 0 → T (L y) = 0) (x : F) (hx : lift T x = 0) :
    lift T (lift L x) = 0 := by
  have h (y : K) (hy : T y = 0) : T (L y) = L (T y) := by rw [hl y hy,hy,map_zero]
  obtain ⟨hr,hi⟩ := constants T ht hx
  rw [commute _ _ _ (h _ ht) (h _ hr) (h _ hi),hx,map_zero]

def extend (P : Base K) (ht : P.T u = 0) : Base F where
  R := lift P.R
  D := lift P.D
  T := lift P.T
  preserveR := stable _ _ ht P.preserveR
  preserveD := stable _ _ ht P.preserveD
  comm _ hx :=
    have he := constants _ ht hx
    commute _ _ _ (P.comm _ ht) (P.comm _ he.1) (P.comm _ he.2)

end Extension

end Focal
end Heat.Flows
