module

public import Heat.Helmholtz.RayLineCriterion

@[expose] public section

/-! Finite analytic line equations, one open guard and unique three-variable reconstruction. -/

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

open Null (atPoint)
open ODEBasis (Derivative derivatives)
variable {o : Point}

variable {Y Z : K → germs 0} {h : Quasi l a} {y : K × ℕ → ℝ} {φ : DataRing l a →+* germs o}


variable {test : Test K} {goal : Result K}

def LineAllows (P : Finset (Poly (K × ℕ))) (q : Poly (K × ℕ)) (l : Fin 3)
    (Y : K → germs 0) :=
  (∀ i, Univariate l (Y i)) ∧ LineTest l Y P ∧ applyAt (readings l Y) q ≠ 0

def compatibleMap (h : Quasi l a) (test : Test K) (goal : Result K)
    (Y : K → germs 0) (φ : DataRing l a →+* germs o) :=
  Extends h (readings l Y) φ ∧ restrictMap φ = Y ∧
    evaluate o (test o (sectionAt φ)) ≠ 0 ∧ goal o (zeroTable (readings l Y)) (sectionAt φ)

def FiniteLine (h : Quasi l a) (test : Test K) (goal : Result K) :=
  ∃ (P : Finset (Poly (K × ℕ))) (q : Poly (K × ℕ)),
    (∀ x, LineAllows P q l (restrictMap (inclusion l a x))) ∧
    ∀ (o : Point) Y, LineAllows P q l Y ↔
      ∃! φ : DataRing l a →+* germs o, compatibleMap h test goal Y φ

theorem CheckedLine.finite [Fintype K] (hh : CheckedLine h test goal) : FiniteLine h test goal := by
  obtain ⟨P,_,hP⟩ := h.finite
  obtain ⟨q,hq,hφ⟩ := hh
  refine ⟨P,q,fun x => ?_,fun o Y => ?_⟩
  · have hs := exact_at h x
    have hu : ∀ i, Univariate l (restrictMap (inclusion l a x) i) :=
      fun _ => restrict_univariate _ _
    refine ⟨hu,(hP _ hu).mpr ?_,?_⟩
    · rw [hs.readings_eq]
      exact (hq _).1
    rw [hs.readings_eq]
    exact (hq _).2
  constructor
  · rintro ⟨hy,he,hn⟩
    obtain ⟨φ,⟨h₁,h₂,h₃⟩,_⟩ := (hφ o (readings l Y)).mp ⟨(hP _ hy).mp he,hn⟩
    exact ⟨φ,⟨h₁,univariate_equal (Y:=restrictMap φ) (fun _ => restrict_univariate _ _)
      hy h₁.readings_eq,h₂,h₃⟩,fun _ hh => hh.1.unique h₁⟩
  rintro ⟨φ,⟨h₁,he,h₂,h₃⟩,_⟩
  have hy : ∀ i, Univariate l (Y i) := he ▸ fun _ => restrict_univariate _ _
  have hv := (hφ o (readings l Y)).mpr
    ⟨φ,⟨h₁,h₂,h₃⟩,fun _ hh => hh.1.unique h₁⟩
  exact ⟨hy,(hP _ hy).mpr hv.1,hv.2⟩

end Ray

end Heat.Helmholtz.Rational
