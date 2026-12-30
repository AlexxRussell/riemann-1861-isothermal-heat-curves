module

public import Heat.Flows.SpeedLeading

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed


namespace Developable

variable {T δ : Derivation ℤ K K} {z x y a b c d e f u v : K}

/-- A rational expression regular at zero, paired with its value there.
The representation uses cross multiplication to avoid partial fractions. -/
def Regular (T : Derivation ℤ K K) (z x a : K) : Prop :=
  ∃ u b, Reg T z u b ∧ b ≠ 0 ∧ Reg T z (x*u) (a*b)

namespace Regular

lemma polynomial (h : Reg T z x a) : Regular T z x a := by
  exact ⟨1,1,.one _ _,one_ne_zero,by simpa only [mul_one] using h⟩

lemma basic (h : T x = 0) : Regular T z x x := polynomial (.basic h)
lemma param : Regular T z z 0 := polynomial .param
lemma zero : Regular T z 0 0 := basic (map_zero _)
lemma one : Regular T z 1 1 := basic T.map_one_eq_zero
lemma two : Regular T z 2 2 := polynomial (.two _ _)

lemma add (h : Regular T z x a) (g : Regular T z y b) : Regular T z (x+y) (a+b) := by
  obtain ⟨u,c,hc,hn,hu⟩ := h
  obtain ⟨v,d,hd,hm,hv⟩ := g
  refine ⟨u*v,c*d,hc.mul hd,mul_ne_zero hn hm,?_⟩
  convert (hu.mul hd).add (hv.mul hc) using 1 <;> ring

lemma mul (h : Regular T z x a) (g : Regular T z y b) : Regular T z (x*y) (a*b) := by
  obtain ⟨u,c,hc,hn,hu⟩ := h
  obtain ⟨v,d,hd,hm,hv⟩ := g
  refine ⟨u*v,c*d,hc.mul hd,mul_ne_zero hn hm,?_⟩
  convert hu.mul hv using 1 <;> ring

lemma neg (h : Regular T z x a) : Regular T z (-x) (-a) := by
  obtain ⟨u,c,hc,hn,hu⟩ := h
  exact ⟨u,c,hc,hn,by rw [neg_mul,neg_mul]; exact hu.neg⟩

lemma sub (h : Regular T z x a) (g : Regular T z y b) : Regular T z (x-y) (a-b) := by
  simpa only [sub_eq_add_neg] using h.add g.neg

lemma sq (h : Regular T z x a) : Regular T z (x^2) (a^2) := by
  simpa only [pow_two] using h.mul h

end Regular

end Developable
end Moving
end Heat.Flows
