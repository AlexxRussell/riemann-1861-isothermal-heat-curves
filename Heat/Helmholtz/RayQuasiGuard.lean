module

public import Heat.Helmholtz.RayPairAtlas

@[expose] public section

/-! The ordinary rank guard becomes one polynomial inequality on finitely many entries of the line table. -/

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


variable {φ : DataRing l a →+* germs o} {h : Quasi l a} {test : Test K}

def sectionAt (φ : DataRing l a →+* germs o) := φ ∘ initial l a

def zeroTable (y : K × ℕ → ℝ) (j : K) := y (j,0)

lemma Extends.sends (hφ : Extends h y φ) (j : K) :
    Send hφ.transfer (a j) (sectionAt φ j) := Send.coord hφ.transfer (j,0)

lemma Extends.initial (hφ : Extends h y φ) (j : K) :
    evaluate o (sectionAt φ j) = zeroTable y j := hφ.1 (j,0)

lemma Quasi.carries (h : Quasi l a) (hc : Carries a f test) : f ∈ DataRing l a := by
  by_cases he : Nonempty Ω
  · obtain ⟨x⟩ := he
    exact (hc (exact_at h x).sends).choose
  have h₀ : f = 0 := funext fun x => (he ⟨x⟩).elim
  rw [h₀]
  exact (DataRing _ _).zero_mem

lemma Quasi.test_polynomial (h : Quasi l a) (hc : Carries a f test) :
    ∃ q : Poly (K × ℕ), applyAt (data l a) q = f ∧
      ∀ {o} {y} {φ : DataRing l a →+* germs o}, Extends h y φ →
        evaluate o (test o (sectionAt φ)) = applyAt y q := by
  obtain ⟨q,hq⟩ := h.carries hc
  refine ⟨q,hq,?_⟩
  intro o y φ hφ
  have he : ∀ j, Send hφ.transfer (data l a j) (φ (gen _ j)) := fun j => Send.coord hφ.transfer j
  have hh := (Send.polynomial he q).eq (hc hφ.sends) hq
  rw [←hh,map_applyAt]
  exact congrArg (fun z => applyAt z q) (funext hφ.1)

end Ray

end Heat.Helmholtz.Rational
