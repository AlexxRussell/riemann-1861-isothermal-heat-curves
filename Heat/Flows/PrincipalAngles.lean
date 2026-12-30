module

public import Heat.Flows.DevelopableParallel
public import Heat.Flows.MovingCoordinates

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

namespace Principal

variable {E : Triad K} {X Y : Derivation ℤ K K}
  {a b c f g s t u v : K}

/-- Three independent entries of the connection of an orthonormal frame. -/
structure Angles (E : Triad K) (X : Derivation ℤ K K) (a b c : K) : Prop where
  rd : act X E.r ⬝ᵥ E.d = a
  rt : act X E.r ⬝ᵥ E.t = b
  dt : act X E.d ⬝ᵥ E.t = c

lemma unit [CharZero K] (X : Derivation ℤ K K) {v : Vec K} (hv : v ⬝ᵥ v = 1) :
    act X v ⬝ᵥ v = 0 := by
  apply mul_left_cancel₀ (two_ne_zero : (2:K) ≠ 0)
  rw [same,hv,Derivation.map_one_eq_zero,mul_zero]

namespace Angles
variable [CharZero K] (h : Angles E X a b c) (m : Metric E 1 1)
include h m

lemma r : act X E.r = a • E.d+b • E.t := by
  have he := m.coeff (v := act X E.r) (a := 0) (b := a) (c := b)
    (by rw [unit X m.rr,zero_mul]) (by rw [h.rd,div_one]) (by rw [h.rt,div_one])
  simpa only [Triad.lin,zero_smul,zero_add] using he

lemma d : act X E.d = (-a) • E.r+c • E.t := by
  have he := m.coeff (v := act X E.d) (a := -a) (b := 0) (c := c)
    (by rw [skew X m.dr,h.rd,mul_one])
    (by rw [unit X (m.dd.trans inv_one),div_one]) (by rw [h.dt,div_one])
  simpa only [Triad.lin,zero_smul,add_zero] using he

lemma n : act X E.t = (-b) • E.r+(-c) • E.d := by
  have he := m.coeff (v := act X E.t) (a := -b) (b := -c) (c := 0)
    (by rw [skew X m.tr,h.rt,mul_one]) (by rw [skew X m.td,h.dt,div_one])
    (by rw [unit X (m.tt.trans inv_one),div_one])
  simpa only [Triad.lin,zero_smul,add_zero] using he

end Angles

end Principal
end Developable
end Moving
end Heat.Flows
