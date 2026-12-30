module

public import Heat.Helmholtz.BasisActive

@[expose] public section

/-! At the first dependent derivative of a variable choose an equation with a nonzero separant. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ODEBasis
open Polynomial
variable {R Ω K : Type*} [CommRing R]
  {X : ℕ → Ω → R} {U : Ultrafilter Ω} {f g : Ω → R} {m n d : ℕ}

variable {S : Subring (Ω → R)} {P Q : Polynomial (Ω → R)}


def Dependent (X : ℕ → Ω → R) (U : Ultrafilter Ω) (n : ℕ) :=
  ∃ P, Below (Low X n) P ∧ Active U P ∧ Vanishes U (P.eval (X n))

lemma smallest [IsDomain R] [CharZero R] (h : Dependent X U n) :
    ∃ P, Below (Low X n) P ∧ Vanishes U (P.eval (X n)) ∧
      ¬ Vanishes U (P.derivative.eval (X n)) := by
  classical
  let Q := fun k => ∃ P, Below (Low X n) P ∧ Active U P ∧
    Vanishes U (P.eval (X n)) ∧ P.natDegree = k
  have he : ∃ k, Q k := by
    obtain ⟨P,hp,ha,hz⟩ := h
    exact ⟨_,P,hp,ha,hz,rfl⟩
  obtain ⟨P,hp,ha,hz,hd⟩ := Nat.find_spec he
  refine ⟨P,hp,hz,fun h' => ?_⟩
  have hh : P.derivative.natDegree < Nat.find he := by
    rw [←hd]
    exact natDegree_derivative_lt (ha.pos hz)
  exact (Nat.find_min he hh) ⟨_,hp.derive,ha.derivative hz,h',rfl⟩

lemma independent_step {x : Ω} (h : Holds X U n x) (hn : ¬ Dependent X U n) :
    Holds X U (n+1) x := by
  intro f hf hz
  obtain ⟨P,hp,rfl⟩ := write hf
  have hc (k) : P.coeff k x = 0 := h _ (hp.coefficients k)
    (not_not.mp fun hk => hn ⟨_,hp,⟨k,hk⟩,hz⟩)
  exact (constant_at P (X n) x (fun k => hc _)).trans (hc 0)

end ODEBasis

end Heat.Helmholtz.Rational
