module

public import Heat.Flows.SpeedNil

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Speed
variable {K : Type*} [Field K] [CharZero K]
variable {T R D : Derivation ℤ K K} {x y z u v w a b c l p q s t : K}

lemma FiniteOrder.euler (h : FiniteOrder T x) (hu : T u = 1) (n : ℕ) (hn : n ≠ 0)
    (he : (n : K)*x + u*T x = 0) : x = 0 := by
  induction h generalizing n with
  | zero => rfl
  | @next x hx ih =>
    have hh := congrArg T he
    simp only [map_add,Derivation.leibniz,smul_eq_mul,Derivation.map_natCast,hu,mul_zero,
      add_zero,map_zero] at hh
    have hd : T x = 0 := by
      apply ih (n+1) (Nat.succ_ne_zero _)
      push_cast
      linear_combination hh
    rw [hd,mul_zero,add_zero] at he
    exact (mul_eq_zero.mp he).resolve_left (Nat.cast_ne_zero.mpr hn)

lemma FiniteOrder.cancel (h : FiniteOrder T x) (hu : T u = 1) (hc : T c = 0)
    (he : c + u*x = 0) : c = 0 := by
  have hh := congrArg T he
  rw [map_add,hc,zero_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hu,map_zero] at hh
  have hx : x = 0 := h.euler hu 1 one_ne_zero (by push_cast; linear_combination hh)
  rwa [hx,mul_zero,add_zero] at he

end Speed
end Heat.Flows
