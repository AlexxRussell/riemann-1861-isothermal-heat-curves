module

public import Heat.Flows.EulerRootDerivative

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace EulerRoot
open Speed
variable {K : Type*} [Field K] {δ : Derivation ℤ K K} {c d x y z r a b : K}

variable {τ Δ : Derivation ℤ K K}

namespace Value

lemma target (h : Value τ δ x r y a) (ht : τ r = 0) (hr : δ r = 0) :
    τ a = 0 ∧ FiniteOrder δ a := by
  induction h with
  | zero => exact ⟨map_zero _,.zero⟩
  | cons hc hf _ ih =>
    exact ⟨by simp [Derivation.leibniz,hc,ht,ih.1],hf.add ((FiniteOrder.const hr).mul ih.2)⟩

lemma divide (h : Value τ δ x r y a) (ht : τ r = 0) (hr : δ r = 0) :
    ∃ z b, Value τ δ x r z b ∧ y = a+(x-r)*z := by
  induction h with
  | zero => exact ⟨_,_,zero,by ring⟩
  | @cons c y a _ _ h ih =>
    obtain ⟨z,b,hz,he⟩ := ih
    have ha := h.target ht hr
    exact ⟨_,_,(scalar ha.1 ha.2).add hz.lift, by rw [he]; ring⟩

lemma unique [CharZero K] (h : Value τ δ x r y a) (k : Value τ δ x r y b)
    (hx : δ x = x) (hn : x ≠ 0) : a = b :=
  sub_eq_zero.mp ((h.sub k).vanish hx hn (sub_self y))

end Value

end EulerRoot
end Heat.Flows
