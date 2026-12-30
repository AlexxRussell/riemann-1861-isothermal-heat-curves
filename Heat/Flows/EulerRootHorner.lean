module

public import Heat.Flows.EulerRootSeparate

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace EulerRoot
open Speed
variable {K : Type*} [Field K] {δ : Derivation ℤ K K} {c d x y z r a b : K}

variable {τ Δ : Derivation ℤ K K}

/-- Evaluation of a polynomial in x at r. The coefficient ring consists
of elements killed by τ and by some power of δ. -/
inductive Value (τ δ : Derivation ℤ K K) (x r : K) : K → K → Prop
  | zero : Value τ δ x r 0 0
  | cons {c y a : K} (hc : τ c = 0) (hd : FiniteOrder δ c) (h : Value τ δ x r y a) :
      Value τ δ x r (c+x*y) (c+r*a)

namespace Value

lemma term (h : Value τ δ x r y a) (hx : δ x = x) (n : ℕ) :
    Positive δ (y*x^(n+1)) := by
  induction h generalizing n with
  | zero => rw [zero_mul]; exact .zero
  | @cons c y a _ hc _ ih =>
    rw [show (c+x*y)*x^(n+1) = c*x^(n+1)+y*x^(n+1+1) by ring]
    exact (Positive.monomial hx hc n).add (ih (n+1))

lemma vanish [CharZero K] (h : Value τ δ x r y a) (hx : δ x = x)
    (hn : x ≠ 0) (hy : y = 0) : a = 0 := by
  induction h with
  | zero => rfl
  | @cons c y a _ hc h ih =>
    have hi := h.term hx 0
    rw [zero_add,pow_one,mul_comm] at hi
    have he := eq_neg_of_add_eq_zero_right hy
    have hz := hi.separate (he.symm ▸ hc.neg)
    rw [ih ((mul_eq_zero.mp hz).resolve_left hn),mul_zero,add_zero]
    rwa [hz,add_zero] at hy

lemma basic (h : Value τ δ x r y a) (hx : τ x = 0) : τ y = 0 := by
  induction h with
  | zero => exact map_zero _
  | cons hc _ _ ih => simp [Derivation.leibniz,hc,hx,ih]

lemma scalar (hc : τ c = 0) (hd : FiniteOrder δ c) : Value τ δ x r c c := by
  simpa using (cons hc hd (zero (x := x) (r := r)))

lemma constant (hc : τ c = 0) (hd : δ c = 0) : Value τ δ x r c c :=
  scalar hc (.const hd)

lemma one : Value τ δ x r 1 1 := constant τ.map_one_eq_zero δ.map_one_eq_zero

lemma variable_x : Value τ δ x r x r := by
  simpa using (cons (map_zero τ) .zero (one (δ := δ) (x := x) (r := r)))

end Value

end EulerRoot
end Heat.Flows
