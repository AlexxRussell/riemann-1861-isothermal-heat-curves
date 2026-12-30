module

public import Heat.Flows.EulerRootProduct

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

lemma derivative (h : Value τ δ x r y a)
    (hp : ∀ {c}, τ c = 0 → τ (Δ c) = 0)
    (hd : ∀ {c}, τ c = 0 → FiniteOrder δ c → FiniteOrder δ (Δ c))
    (hx : Value τ δ x r (Δ x) b) :
    ∃ f, Value τ δ x r (Δ y) f := by
  induction h with
  | zero => rw [map_zero]; exact ⟨_,zero⟩
  | @cons c y a hc hk h ih =>
    obtain ⟨f,hf⟩ := ih
    rw [map_add,Derivation.leibniz,smul_eq_mul,smul_eq_mul]
    exact ⟨_, (scalar (hp hc) (hd hc hk)).add (hf.lift.add (h.mul hx))⟩

lemma closed (c : K) (hc : τ c = 0) (hd : FiniteOrder δ c)
    (hp : ∀ {t}, τ t = 0 → τ (δ t) = 0)
    (he : ∀ {t}, τ t = 0 → δ (Δ t) = Δ (δ t)) :
    FiniteOrder δ (Δ c) := by
  induction hd with
  | zero => rw [map_zero]; exact .zero
  | next _ ih => apply FiniteOrder.next; rw [he hc]; exact ih (hp hc)

lemma retarget (h : Value τ δ x r y a) (s : K) : ∃ b, Value τ δ x s y b := by
  induction h with
  | zero => exact ⟨_,zero⟩
  | cons hc hf _ ih =>
    obtain ⟨_,hi⟩ := ih
    exact ⟨_,cons hc hf hi⟩

end Value

end EulerRoot
end Heat.Flows
