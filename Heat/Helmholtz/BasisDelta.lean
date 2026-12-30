module

public import Heat.Helmholtz.BasisCancel

@[expose] public section

/-! A derivation on the common coefficient domain acts on families and raises variable rank by the number of dependent functions. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ODEBasis
open Polynomial
variable {R Ω K : Type*} [CommRing R]
  {X : ℕ → Ω → R} {U : Ultrafilter Ω} {f g : Ω → R} {m n d : ℕ}

variable {S : Subring (Ω → R)} {P Q : Polynomial (Ω → R)}


structure Derivative (R : Type*) [CommRing R] where
  act : R →+ R
  rule : ∀ a b, act (a*b) = act a*b + a*act b

def step (D : Derivative R) (f : Ω → R) (x : Ω) : R := D.act (f x)

def Orderly (D : Derivative R) (X : ℕ → Ω → R) (d : ℕ) :=
  0 < d ∧ ∀ n, step D (X n) = X (n+d)

variable {D : Derivative R}

lemma step_add (D : Derivative R) (f g : Ω → R) : step D (f+g) = step D f + step D g :=
  funext fun _ => map_add _ _ _

lemma step_mul (D : Derivative R) (f g : Ω → R) :
    step D (f*g) = step D f*g + f*step D g :=
  funext fun _ => D.rule _ _

lemma step_int (D : Derivative R) (n : ℤ) : step D (n : Ω → R) = 0 := by
  have h1 : D.act 1 = 0 := by
    have h := D.rule 1 1
    rw [one_mul,mul_one,one_mul] at h
    exact add_eq_left.mp h.symm
  funext x
  change D.act (atIndex x (n : Ω → R)) = 0
  rw [map_intCast,←zsmul_one,map_zsmul,h1,smul_zero]

lemma Orderly.low (h : Orderly D X d) (hf : f ∈ Low X n) : step D f ∈ Low X (n+d) := by
  refine (induct_low (P:=fun f => f ∈ Low X n ∧ step D f ∈ Low X (n+d)) hf ?_ ?_ ?_ ?_).2
  · intro j
    rw [step_int]
    exact ⟨intCast_mem _ _,(Low _ _).zero_mem⟩
  · intro i hi
    rw [h.2 i]
    exact ⟨coord _ hi,coord X (Nat.add_lt_add_right hi d)⟩
  · rintro a b ⟨ha,h₁⟩ ⟨hb,h₂⟩
    rw [step_add]
    exact ⟨(Low _ _).add_mem ha hb,(Low _ _).add_mem h₁ h₂⟩
  rintro a b ⟨ha,h₁⟩ ⟨hb,h₂⟩
  have he := mono X (Nat.le_add_right n d)
  rw [step_mul]
  exact ⟨(Low _ _).mul_mem ha hb,(Low _ _).add_mem
    ((Low _ _).mul_mem h₁ (he hb)) ((Low _ _).mul_mem (he ha) h₂)⟩

end ODEBasis

end Heat.Helmholtz.Rational
