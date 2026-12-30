module

public import Heat.Helmholtz.BasisDelta

@[expose] public section

/-! The separant is the coefficient of the new highest derivative at every subsequent prolongation. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ODEBasis
open Polynomial
variable {R Ω K : Type*} [CommRing R]
  {X : ℕ → Ω → R} {U : Ultrafilter Ω} {f g : Ω → R} {m n d : ℕ}

variable {S : Subring (Ω → R)} {P Q : Polynomial (Ω → R)}

variable {D : Derivative R}


lemma Orderly.chain (h : Orderly D X d) (hp : Below (Low X n) P) :
    ∃ z ∈ Low X (n+d), step D (P.eval (X n)) = P.derivative.eval (X n)*X (n+d) + z := by
  induction hp with
  | scalar hf =>
    refine ⟨_,h.low hf,?_⟩
    rw [derivative_C,eval_C,eval_zero,zero_mul,zero_add]
  | X =>
    exact ⟨0,(Low _ _).zero_mem,by rw [eval_X,h.2 n,derivative_X,eval_one,one_mul,add_zero]⟩
  | add _ _ ih jh =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hk⟩ := jh
    refine ⟨_,(Low _ _).add_mem ha hb,?_⟩
    rw [map_add,eval_add,eval_add,step_add,he,hk]
    ring
  | mul hp hq ih jh =>
    obtain ⟨a,ha,he⟩ := ih
    obtain ⟨b,hb,hk⟩ := jh
    have hi := mono X (Nat.le_add_right n d)
    have hn := coord X (show n < n+d by have := h.1;omega)
    refine ⟨_,(Low _ _).add_mem ((Low _ _).mul_mem ha (hq.at_mem hi hn))
      ((Low _ _).mul_mem (hp.at_mem hi hn) hb),?_⟩
    rw [derivative_mul,eval_add,eval_mul,eval_mul,eval_mul,step_mul,he,hk]
    ring

lemma Orderly.persist (h : Orderly D X d)
    (hf : f ∈ Low X n) (hg : g ∈ Low X n) (k : ℕ) :
    ∃ z ∈ Low X (n+k*d), (step D)^[k] (f * X n + g) = f * X (n+k*d) + z := by
  induction k with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero]
    exact ⟨g,hg,rfl⟩
  | succ k ih =>
    obtain ⟨z,hz,he⟩ := ih
    rw [Function.iterate_succ_apply',he,step_add,step_mul,h.2,Nat.succ_mul,←Nat.add_assoc]
    have he' := h.low ((mono X (Nat.le_add_right n (k*d))) hf)
    have hi := coord X (show n+k*d < n+k*d+d by have := h.1;omega)
    exact ⟨_,(Low _ _).add_mem ((Low _ _).mul_mem he' hi) (h.low hz),by ring⟩

end ODEBasis

end Heat.Helmholtz.Rational
