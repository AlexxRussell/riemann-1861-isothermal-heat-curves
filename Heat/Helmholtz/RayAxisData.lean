module

public import Heat.Helmholtz.RayAxial

@[expose] public section

/-! Admissibility is a condition on numbers alone. It uses the universal polynomial identities and a factorial bound in one direction. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Heat.Helmholtz.Rational.Cauchy (First Law Along Admissible axial)
open Realize (Invariant gen Transfer Send)
variable {l : Fin 3} {K : Type} {a : K → Batch p} {c : Bool → Batch p}

variable {o : Point} {y : K × ℕ → ℝ} {χ : DataRing l a →+* ℝ}


def Factorial (y : K × ℕ → ℝ) :=
  ∃ M B : ℝ, 1 ≤ M ∧ 1 ≤ B ∧ ∀ j n, ‖y (j,n)‖ ≤ Realize.bound M B n

def Consistent (l : Fin 3) (a : K → Batch p) (y : K × ℕ → ℝ) :=
  Realize.Compatible (data l a) y ∧ Factorial y

def Values (χ : DataRing l a →+* ℝ) (y : K × ℕ → ℝ) :=
  ∀ j, χ (gen (data l a) j) = y j

lemma unique_values {ψ : DataRing l a →+* ℝ} (h : Values χ y) (k : Values ψ y) : χ = ψ := by
  apply RingHom.ext
  intro b
  obtain ⟨q,rfl⟩ := Realize.generated (data l a) b
  rw [map_applyAt,map_applyAt,show χ ∘ gen (data l a) = y from funext h,
    show ψ ∘ gen (data l a) = y from funext k]

lemma lift_values : Realize.Compatible (data l a) y ↔ ∃ χ : DataRing l a →+* ℝ, Values χ y := by
  constructor
  · intro h
    have hp : Realize.Compatible (gen (data l a)) y := by
      intro q hq
      apply h
      rw [←Realize.gen_apply,hq]
      rfl
    exact hp.lift (Realize.generated _)
  rintro ⟨χ,hχ⟩ q hq
  have hh : applyAt (gen (data l a)) q = 0 := Subtype.ext ((Realize.gen_apply _ _).trans hq)
  rw [←show χ ∘ gen (data l a) = y from funext hχ,←map_applyAt,hh,map_zero]

lemma admissibility (h : Quasi l a) (hχ : Values χ y) :
    Factorial y ↔ Admissible (h.invariant.space χ) l (initial l a) := by
  have he (j : K) (k : ℕ) :
      (h.invariant.space χ).χ ((h.invariant.space χ).word (List.replicate k l) (initial l a j)) =
        y (j,k) := by
    rw [←hχ,←h.axial χ]
    rfl
  simp only [Factorial,Cauchy.Admissible,Cauchy.Along,he]

end Ray

end Heat.Helmholtz.Rational
