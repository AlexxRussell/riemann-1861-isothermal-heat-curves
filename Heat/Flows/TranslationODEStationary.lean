module

public import Heat.Flows.TranslationODERelation

@[expose] public section

noncomputable section
namespace Heat.Flows

namespace TranslationODE
open Speed
variable {K : Type*} [Field K] [CharZero K]
    {D : Derivation ℤ K K} {x y z w a b c d e f g k l m p q u v t h : K}

variable {j : K} {R : Derivation ℤ K K}

lemma exp_affine (hn : j ≠ 0) (hj : D j = 2*j) (hp : D (D p) = 0) (hb : D (D b) = 0)
    (he : D (D (p+j*b)) = 0) : b = 0 := by
  simp only [map_add,Derivation.leibniz,smul_eq_mul,hp,hj,hb,d_two] at he
  have hz : b+D b = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (show (4:K) ≠ 0 by norm_num) hn)
    linear_combination he
  have hh := congrArg D hz
  rw [map_add,hb,add_zero,map_zero] at hh
  rwa [hh,add_zero] at hz

lemma Row.stationary (h : Row D R j 0 u 0 f) (hu : D u = 0)
    (hn : j ≠ 0) (hj : D j = 2*j) (hr : R u = 0) (hk : R (D (R f)) = D (R (R f))) :
    D (evolve D R j 0 u 0 f) = 0 ∧ R (evolve D R j 0 u 0 f) = 0 := by
  have he : evolve D R j 0 u 0 f =
      R (R f) + j*(R (R f) + 2*u*D (R f)) := by
    simp only [evolve,hu]; ring
  have hv := h.stable
  rw [he] at hv
  have hk' : D (2*u*D (R f)) = 0 := by
    rw [Derivation.leibniz,Derivation.leibniz,d_two,hu,h.first]
    simp
  have hb := exp_affine hn hj h.second (by rw [map_add,hk',add_zero,h.second]) hv
  rw [he,hb,mul_zero,add_zero]
  have hx := congrArg D hb
  rw [map_add,hk',add_zero,map_zero] at hx
  refine ⟨hx,?_⟩
  have hy := congrArg R hb
  rw [map_add,Derivation.leibniz,Derivation.leibniz,d_two,hr,hk,hx] at hy
  simpa using hy

end TranslationODE
end Heat.Flows
