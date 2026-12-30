module

public import Heat.Helmholtz.RayQuasiGuard

@[expose] public section

/-! Analytic realization of a line table with a polynomial guard and a transferred local conclusion. -/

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


variable {test : Test K} {goal : Result K}

def CheckedLine (h : Quasi l a) (test : Test K) (goal : Result K) :=
  ∃ q : Poly (K × ℕ),
    (∀ x, Consistent l a (origin l a x) ∧ applyAt (origin l a x) q ≠ 0) ∧
    ∀ o y, Consistent l a y ∧ applyAt y q ≠ 0 ↔
      ∃! φ : DataRing l a →+* germs o,
        Extends h y φ ∧ evaluate o (test o (sectionAt φ)) ≠ 0 ∧
        goal o (zeroTable y) (sectionAt φ)

theorem Quasi.checked [Fintype K] (h : Quasi l a) (hc : Carries a f test)
    (hg : Good (readAt p) f)
    (hb : ∀ {I : Type} {s : I → Batch p} {o : Point} {y : K → ℝ}
      {φ : Transfer s o} {t : K → germs o}, (∀ j, Send φ (a j) (t j)) →
      (∀ j, evaluate o (t j) = y j) → evaluate o (test o t) ≠ 0 → goal o y t) :
    CheckedLine h test goal := by
  obtain ⟨q,hq,hg'⟩ := h.test_polynomial hc
  refine ⟨q,fun x => ⟨(exact_at h x).consistent,?_⟩,fun o y => ?_⟩
  · change applyAt (readAt p x ∘ data l a) q ≠ 0
    rw [←map_applyAt,hq]
    exact hg x
  constructor
  · rintro ⟨hy,hq⟩
    obtain ⟨φ,hφ,_⟩ := (h.realize o).mp hy
    have hn : evaluate o (test o (sectionAt φ)) ≠ 0 := by rwa [hg' hφ]
    exact ⟨φ,⟨hφ,hn,hb hφ.sends hφ.initial hn⟩,fun ψ hψ => hψ.1.unique hφ⟩
  rintro ⟨φ,⟨hφ,hn,_⟩,_⟩
  exact ⟨hφ.consistent,by rwa [←hg' hφ]⟩

end Ray

end Heat.Helmholtz.Rational
