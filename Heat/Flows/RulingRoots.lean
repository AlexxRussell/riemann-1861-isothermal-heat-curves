module

public import Heat.Flows.ShearAlternatives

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

omit [CharZero K] in
lemma centered (ht : δ t = 1) (hb : δ B = 0) : δ (t-B) = 1 := by rw [map_sub,ht,hb,sub_zero]

omit [CharZero K] in
lemma translate (hb : δ B = 0) (t : K) : Reg δ (t-B) t B := by
  simpa only [sub_add_cancel,zero_add] using
    (Reg.param (T := δ) (u := t-B)).add (.basic hb)

/-- If a cubic is a relative invariant and the velocity of the
parameter is polynomial, its roots are advected by that velocity.
This includes the case of a triple root. -/
lemma advect {f : K} (ht : δ t = 1) (hb : δ B = 0) (hq : δ Q = 0)
    (hB : δ (L B) = 0) (hQ : δ (L Q) = 0)
    (hn : t-Q ≠ 0) (hv : Reg δ (t-B) (L t) f) (hg : Reg δ (t-B) r g)
    (he : L ((t-Q)^2*(t-B)) = r*((t-Q)^2*(t-B))) : L B = f := by
  have heq : 2*(L t-L Q)*(t-B)+(t-Q)*(L t-L B) = r*(t-Q)*(t-B) := by
    rw [Derivation.leibniz,d_sq,map_sub,map_sub,smul_eq_mul,smul_eq_mul] at he
    apply mul_left_cancel₀ hn
    linear_combination he
  have h₁ := hv.sub (.basic hB)
  by_cases hh : B = Q
  · subst Q
    have h₂ : 3*(L t-L B)-r*(t-B) = 0 := by
      apply mul_left_cancel₀ hn
      linear_combination heq
    have h₃ : δ 3 = 0 := by simpa using δ.map_natCast 3
    have hr := (((Reg.basic h₃).mul h₁).sub (hg.mul .param)).vanish (centered ht hb) h₂
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show 3*(f-L B) = 0 by simpa using hr)).resolve_left
      (by norm_num)) |>.symm
  have hw := (translate hb t).sub (.basic hq)
  have hr := ((((Reg.two _ _).mul (hv.sub (.basic hQ))).mul Reg.param).add
    (hw.mul h₁) |>.sub ((hg.mul hw).mul .param)).vanish (centered ht hb) (sub_eq_zero.mpr heq)
  have hz : (B-Q)*(f-L B) = 0 := by simpa using hr
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hh))).symm

end Shear
end Moving
end Heat.Flows
