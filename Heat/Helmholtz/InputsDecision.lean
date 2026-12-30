module

public import Heat.Helmholtz.InputsGate

@[expose] public section

/-! A single numerator tests any nonzero rational differential guard on accepted data. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Parametric
open Null (germs)
open Line (evaluate)
open Realize (ringAt Compatible Send Transfer)
open Ray (Univariate)
open Heat.Helmholtz.Rational.Cauchy (First)
variable {Ω : Type} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

open MvPolynomial (pderiv)
open Fibre (pointAt sample)
open Ray (data data_succ keep_known)
variable {b : Fin n → K} {s : I → Batch p} {t : J → Batch p} {f : Batch p}

variable {Ω' Ω'' : Type} {ρ : Ω' → Ω}

open Null (rep atPoint diff)
variable {z : Point} {A : Scalar} {r : ℤ}

variable {C : LineChart a r n} {z : C.chart.State → ℝ}
  {v : Fin C.chart.count → germs 0} {ψ : C.Map o}

def Certifies (a : K → Batch p) (test : Ray.Test K) (P : Poly (FirstOrder K)) :=
  (∀ x, Applies a P x) ∧
    ∀ {o : Point} {I : Type} {s : I → Batch p} {φ : Transfer s o} {T : K → germs o},
      (∀ j, Send φ (a j) (T j)) → applyAt (evaluated T) P ≠ 0 →
        evaluate o (test o T) ≠ 0

theorem decision {test : Ray.Test K} (h : Ray.Carries a f test)
    (hg : Good (readAt p) f) (hk : Known (readAt p) (field a) f) :
    ∃ P, Certifies a test P := by
  obtain ⟨d,P,hd,hP⟩ := hk
  refine ⟨P,fun x => ?_,?_⟩
  · rw [Applies,←map_applyAt,←hP,map_mul]
    exact mul_ne_zero (hd x) (hg x)
  intro o I s φ T hT he
  let U := Sum.elim T (fun j : Ends K => Line.grad (T j.2) j.1)
  have hu : ∀ j, Send φ (field a j) (U j) := by
    rintro (j|⟨i,j⟩)
    · exact hT j
    exact (hT j).grad i
  have hh := ((Send.polynomial hu d).mul (h hT)).eq (Send.polynomial hu P) hP
  have hv : evaluate o ∘ U = evaluated T := by
    funext j
    rcases j with j|j <;> rfl
  rw [←hv,←map_applyAt,←hh,map_mul] at he
  exact (mul_ne_zero_iff.mp he).2

lemma Certifies.passes {test : Ray.Test K} {P : Poly (FirstOrder K)}
    (h : Certifies a test P) (hs : C.chart.Solves z v ψ) (hp : C.Passes P z v) :
    evaluate o (test o (C.out ψ)) ≠ 0 := by
  obtain ⟨φ,hφ⟩ := LineChart.transferred hs
  exact h.2 hφ ((LineChart.test hs P).mp hp)

lemma Certifies.initial {test : Ray.Test K} {P : Poly (FirstOrder K)}
    (h : Certifies a test P) (x : Ω) : applyAt (evaluated (fun j => a j x)) P ≠ 0 := by
  have he : (evaluated (fun j => a j x)) = readAt p x ∘ field a := by
    funext j
    rcases j with j|⟨i,j⟩ <;> rfl
  rw [he]
  exact h.1 x

end Parametric

end Heat.Helmholtz.Rational
