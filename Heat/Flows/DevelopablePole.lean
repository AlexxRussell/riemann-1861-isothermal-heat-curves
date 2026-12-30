module

public import Heat.Flows.DevelopableAction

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

variable {t j G B : K}

def shift (δ : Derivation ℤ K K) (f : K) := δ f + 2*f
def test (δ : Derivation ℤ K K) (f : K) := shift δ (shift δ (δ (δ f)))

/-- The double roots of the Euler operator are 0 and −2. A moving
pole of any other order survives, including order one. -/
lemma Euler.pole [CharZero K] (h : Euler T δ z) (ht : δ t = j*t) (hj : T j = 0)
    (h₀ : 0 ≠ j) (h₂ : 2 ≠ j) (hx : δ (δ x) = 0) (hn : x ≠ 0)
    (hG : Regular T z (t*G) a) (hB : Regular T z (t*B) b) (ha : a ≠ 0) :
    test δ (G*x+2*B*δ x) ≠ 0 := by
  have start : Leading T δ z x t (G*x+2*B*δ x) := by
    refine ⟨_,_,_,_,hG,Regular.two.mul hB,ha,?_⟩
    ring
  have go {f : K} (hf : Leading T δ z x t f) : Leading T δ z x t (δ f) := by
    simpa only [zero_mul,add_zero] using h.act ht (Regular.zero.sub (.basic hj)) h₀ hx hf
  have go' {f : K} (hf : Leading T δ z x t f) : Leading T δ z x t (shift δ f) :=
    h.act ht (Regular.two.sub (.basic hj)) h₂ hx hf
  exact h.exclude hx hn (go' (go' (go (go start))))

end Developable
end Moving
end Heat.Flows
