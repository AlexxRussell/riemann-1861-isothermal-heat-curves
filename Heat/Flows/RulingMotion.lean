module

public import Heat.Flows.RulingRoots

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Shear
variable [CharZero K]
variable {S : Frame K} {a u A B Q C : K}

variable {δ L : Derivation ℤ K K} {t k r g : K}

lemma advect_scaled {f p : K} (ht : δ t = 1) (hb : δ B = 0) (hq : δ Q = 0)
    (hp : ∀ x, δ x = 0 → δ (L x) = 0)
    (hn : t-Q ≠ 0) (hk : k ≠ 0) (hh : δ k = 0)
    (hv : Reg δ (t-B) (L t) f) (hg : Reg δ (t-B) r g)
    (h : p = k*(t-Q)^2*(t-B)) (he : L p = r*p) : L B = f := by
  have h₁ : δ (L k/k) = 0 := by simp [Derivation.leibniz_div,hp _ hh,hh]
  refine advect ht hb hq (hp _ hb) (hp _ hq) hn hv (hg.sub (.basic h₁)) ?_
  rw [h,mul_assoc k,Derivation.leibniz,smul_eq_mul,smul_eq_mul] at he
  apply mul_left_cancel₀ hk
  rw [← mul_assoc k (r-L k/k),mul_sub k r,mul_div_cancel₀ _ hk]
  linear_combination he

end Shear
end Moving
end Heat.Flows
