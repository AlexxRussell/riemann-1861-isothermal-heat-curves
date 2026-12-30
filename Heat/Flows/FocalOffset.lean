module

public import Heat.Flows.FocalFactor

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

variable {P : Base K} {t u v x y z a b c k : K}

variable {w m n g e : K}

namespace Factor
variable (h : Factor P a t) (l : Factor P b u)
include h l

lemma offset (hr : P.R t = 1) (hne : a ≠ b) :
    Val P t u (u-P.R u*t) ∧ u-P.R u*t ≠ 0 := by
  have he : P.R (P.R u) = 0 := by
    rcases l.affine with hl|hl <;> rw [hl] <;> simp [Derivation.map_one_eq_zero]
  have hu := P.preserveR _ l.tt
  constructor
  · have hv : Val P t (u-P.R u*t) (u-P.R u*t) :=
      .const (by rw [map_sub,Derivation.leibniz,he,hr]; simp)
        (by simp [Derivation.leibniz,h.tt,l.tt,hu])
    exact (hv.add ((Val.const he hu).mul Val.param)).congr (by ring) (by ring)
  · rw [l.rt]
    have ht := h.rt.symm.trans hr
    have he' : u-b*u*t = u*(a-b)*t := by linear_combination -u*ht
    rw [he']
    exact mul_ne_zero (mul_ne_zero l.nz (sub_ne_zero.mpr hne)) h.nz

lemma trace (hr : P.R t = 1) (hne : a ≠ b) : Val P t (t*(a+b)) 1 := by
  obtain ⟨hu,hn⟩ := h.offset l hr hne
  have he : P.R (P.R u) = 0 := by
    rcases l.affine with hl|hl <;> rw [hl] <;> simp [Derivation.map_one_eq_zero]
  have hb := (Val.const he (P.preserveR _ l.tt)).div hu hn
  have hv : P.R u/u = b := by rw [l.rt,mul_div_cancel_right₀ _ l.nz]
  rw [hv] at hb
  refine ((Val.one _ _).add hb.raised).congr ?_ (by ring)
  linear_combination -(h.rt.symm.trans hr)

lemma tj (hr : P.R t = 1) (hne : a ≠ b) :
    Val P t (t*(P.D u/u-P.D t/t)) (-P.D t) := by
  obtain ⟨hu,hn⟩ := h.offset l hr hne
  have hd := (Val.const l.rd (P.preserveD _ l.tt)).div hu hn
  refine (hd.raised.sub (Val.dt _ hr h.tt)).congr ?_ (by ring)
  have := h.nz
  field_simp

end Factor

end Focal
end Heat.Flows
