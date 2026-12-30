module

public import Heat.Flows.EulerPoleLead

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


namespace Exceptional
namespace Lead
variable {S : Frame K} {x r y z a b : K} {m n : ℕ}

lemma parameter (hr : Coeff S r) : At S x r (x-r) 0 := by
  simpa using (EulerRoot.Value.variable_x (x := x) (r := r)).sub hr.val

lemma up (h : Lead S x r m y a) (hr : Coeff S r) (k : m < n) :
    Lead S x r n y 0 := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le k.le
  have hd : d ≠ 0 := by rintro rfl; exact lt_irrefl _ k
  unfold Lead at *
  have ht := ((parameter (x := x) hr).pow d).mul h
  rw [zero_pow hd,zero_mul] at ht
  rw [pow_add,mul_comm ((x-r)^m),mul_assoc]
  exact ht

lemma vanish [CharZero K] (h : Lead S x r m y a) (H : Hyp S x) (hy : y = 0) :
    a = 0 := H.at_zero h (by rw [hy,mul_zero])

lemma lower (h : Lead S x r (m+1) y 0) (hr : Coeff S r)
    (hn : x-r ≠ 0) : ∃ b, Lead S x r m y b := by
  unfold Lead at *
  obtain ⟨z,b,k,he⟩ := h.divide hr.basic hr.fixed
  rw [zero_add,pow_succ',mul_assoc] at he
  exact ⟨b,by rwa [mul_left_cancel₀ hn he]⟩

lemma d_power (Δ : Derivation ℤ K K) (a : K) (n : ℕ) :
    a*Δ (a^n) = (n : K)*Δ a*a^n := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Derivation.leibniz_pow,smul_eq_mul,nsmul_eq_mul,Nat.add_sub_cancel]
    ring

end Lead

end Exceptional
end Shear
end Moving
end Heat.Flows
