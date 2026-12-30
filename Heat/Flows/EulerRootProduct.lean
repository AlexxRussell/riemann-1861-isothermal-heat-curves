module

public import Heat.Flows.EulerRootHorner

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

lemma add (h : Value τ δ x r y a) (k : Value τ δ x r z b) :
    Value τ δ x r (y+z) (a+b) := by
  induction h generalizing z b with
  | zero => simpa only [zero_add] using k
  | @cons c y a hc hd h ih =>
    cases k with
    | zero => rw [add_zero,add_zero]; exact cons hc hd h
    | @cons d z b he hf k =>
      convert cons (c := c+d) (by rw [map_add,hc,he,zero_add]) (hd.add hf) (ih k) using 1 <;> ring

lemma neg (h : Value τ δ x r y a) : Value τ δ x r (-y) (-a) := by
  induction h with
  | zero => rw [neg_zero]; exact .zero
  | @cons c y a hc hd _ ih =>
    convert cons (c := -c) (by rw [map_neg,hc,neg_zero]) hd.neg ih using 1 <;> ring

lemma sub (h : Value τ δ x r y a) (k : Value τ δ x r z b) :
    Value τ δ x r (y-z) (a-b) := by simpa only [sub_eq_add_neg] using h.add k.neg

lemma scale (h : Value τ δ x r y a) (hc : τ c = 0) (hd : FiniteOrder δ c) :
    Value τ δ x r (c*y) (c*a) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | @cons d y a he hf _ ih =>
    convert cons (c := c*d) (by simp [Derivation.leibniz,hc,he]) (hd.mul hf) ih using 1 <;> ring

lemma lift (h : Value τ δ x r y a) : Value τ δ x r (x*y) (r*a) := by
  simpa only [zero_add] using cons (map_zero τ) .zero h

lemma mul (h : Value τ δ x r y a) (k : Value τ δ x r z b) :
    Value τ δ x r (y*z) (a*b) := by
  induction h with
  | zero => rw [zero_mul,zero_mul]; exact .zero
  | cons hc hd _ ih =>
    convert (k.scale hc hd).add ih.lift using 1 <;> ring

lemma pow (h : Value τ δ x r y a) (n : ℕ) : Value τ δ x r (y^n) (a^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

lemma nat (n : ℕ) : Value τ δ x r (n : K) (n : K) :=
  constant (τ.map_natCast n) (δ.map_natCast n)

end Value

end EulerRoot
end Heat.Flows
