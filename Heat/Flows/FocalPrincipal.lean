module

public import Heat.Flows.FocalTrace

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Focal
variable {K : Type*} [Field K]
open Speed

lemma roots_of_square [CharZero K] {P : Base K} {g u a : K}
    (rg : P.R g = -g^2/2-2*u) (ru : P.R u = -2*g*u)
    (tg : P.T g = 0) (tu : P.T u = 0) (hz : a ≠ 0) (ha : a^2 = u) :
    Roots P (g/2+a) (g/2-a) := by
  have hr : P.R a = -g*a := by
    have he := congrArg P.R ha
    rw [d_sq,ru,← ha] at he
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hz)
    linear_combination he
  have ht : P.T a = 0 := by
    have he := congrArg P.T ha
    rw [d_sq,tu] at he
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero two_ne_zero hz)
  constructor
  · intro he
    apply hz
    linear_combination he/2
  · rw [map_add,hr,Derivation.leibniz_div,rg,d_two,smul_zero,sub_zero,
      smul_eq_mul,smul_eq_mul,← ha]
    ring
  · rw [map_sub,hr,Derivation.leibniz_div,rg,d_two,smul_zero,sub_zero,
      smul_eq_mul,smul_eq_mul,← ha]
    ring
  · simp [ht,Derivation.leibniz_div,d_two,tg]
  · simp [ht,Derivation.leibniz_div,d_two,tg]

lemma rigid_of_square [CharZero K] {P : Base K} {g u a c w : K}
    (rg : P.R g = -g^2/2-2*u) (ru : P.R u = -2*g*u)
    (tg : P.T g = 0) (tu : P.T u = 0) (hz : a ≠ 0) (ha : a^2 = u)
    (hv : Variation P g (g^2/4-u) c w) (hc : P.Compatible g c) : P.D g = 0 := by
  have hs : g/2+a+(g/2-a) = g := by ring
  have hp : (g/2+a)*(g/2-a) = g^2/4-u := by rw [← ha];ring
  have h := roots_of_square rg ru tg tu hz ha
  have he : Variation P (g/2+a+(g/2-a)) ((g/2+a)*(g/2-a)) c w := by
    rw [hs,hp]
    exact hv
  rw [← hs] at hc
  obtain ⟨hd,hd'⟩ := h.rigidity he hc
  rw [← hs,map_add,hd,hd',zero_add]

namespace Surface
variable {S : Surface K} {a b : K}

namespace Flat
variable (h : S.Flat)
include h
variable [CharZero K]

theorem mean {L : K → K} (hl : S.P.Laplace S.g S.q S.c S.z L)
    (hc : S.P.Compatible S.g S.c) (hz : a ≠ 0) (ha : a^2 = S.U) :
    S.P.D S.g = 0 :=
  rigid_of_square h.rg h.ru h.tg h.tu hz ha (h.parallel.variation hl) hc

end Flat
end Surface

end Focal
end Heat.Flows
