module

public import Heat.Helmholtz.BasisChain

@[expose] public section

/-! One ordinary equation and a nonvanishing separant impose all higher equations on a single large set. -/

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


lemma step_zero (D : Derivative R) {x : Ω} (h : f x = 0) (k : ℕ) :
    (step D)^[k] f x = 0 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply',step,ih,map_zero]

lemma Orderly.watch [IsDomain R] [CharZero R] (h : Orderly D X d)
    (hn : Dependent X U n) :
    ∀ᶠ x in U, ∀ k, LinearAt X U (n+d+k*d) x := by
  obtain ⟨P,hp,hz,ha⟩ := smallest hn
  obtain ⟨z,hz',he⟩ := h.chain hp
  have hm := hp.derive.at_mem (mono X (Nat.le_add_right n d))
    (coord X (show n < n+d by have := h.1;omega))
  filter_upwards [hz,away ha] with x hx h₁
  intro k
  obtain ⟨b,hb,h₂⟩ := h.persist hm hz' k
  have hk (y) (hy : P.eval (X n) y = 0) :
      (P.derivative.eval (X n)*X (n+d+k*d)+b) y = 0 := by
    rw [←h₂,←he]
    exact step_zero D hy (k+1)
  exact ⟨_,mono X (Nat.le_add_right _ _) hm,b,hb,hz.mono hk,hk x hx,h₁⟩

end ODEBasis

end Heat.Helmholtz.Rational
