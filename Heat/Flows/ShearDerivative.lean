module

public import Heat.Flows.ShearCubic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


variable {S : Frame K}

namespace Shear
variable [CharZero K]

variable {t c₀ c₁ c₂ c₃ : K} {δ : Derivation ℤ K K}

def Cubic (δ : Derivation ℤ K K) (x : K) := δ (δ (δ (δ x))) = 0

omit [CharZero K] in
lemma derivatives (ht : δ t = 1) (h₀ : δ c₀ = 0) (h₁ : δ c₁ = 0)
    (h₂ : δ c₂ = 0) (h₃ : δ c₃ = 0) :
    δ (eval t c₀ c₁ c₂ c₃) = c₁+2*t*c₂+3*t^2*c₃ ∧
    δ (δ (eval t c₀ c₁ c₂ c₃)) = 2*c₂+6*t*c₃ ∧
    δ (δ (δ (eval t c₀ c₁ c₂ c₃))) = 6*c₃ ∧ Cubic δ (eval t c₀ c₁ c₂ c₃) := by
  have h3 : δ 3 = 0 := by simpa using δ.map_natCast 3
  have h6 : δ 6 = 0 := by simpa using δ.map_natCast 6
  have ha : δ (eval t c₀ c₁ c₂ c₃) = c₁+2*t*c₂+3*t^2*c₃ := by
    simp only [eval,map_add,Derivation.leibniz,smul_eq_mul,h₀,h₁,h₂,h₃,ht]
    ring
  have hb : δ (δ (eval t c₀ c₁ c₂ c₃)) = 2*c₂+6*t*c₃ := by
    rw [ha]
    simp only [map_add,Derivation.leibniz,smul_eq_mul,h₁,h₂,h₃,ht,d_two,h3,d_sq]
    ring
  have hc : δ (δ (δ (eval t c₀ c₁ c₂ c₃))) = 6*c₃ := by
    rw [hb]
    simp only [map_add,Derivation.leibniz,smul_eq_mul,h₂,h₃,ht,d_two,h6]
    ring
  refine ⟨ha,hb,hc,?_⟩
  unfold Cubic
  rw [hc,Derivation.leibniz,h6,h₃,smul_zero,smul_zero,add_zero]

end Shear
end Moving
end Heat.Flows
