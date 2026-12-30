module

public import Heat.Helmholtz.InputsCanonical

@[expose] public section

/-! Combine eleven real directions in one finite collection of analytic line charts. -/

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

variable [Fintype K] {v : Ends K → ℝ}

abbrev Menu (a : K → Batch p) (n : ℕ) :=
  ∀ j : Fin 11, Finset (LineChart a j.val n)

def Available (a : K → Batch p) (n : ℕ) (x : Ω) :=
  (∃ j : Fin 11, Injects a x j.val) ∧ Budget a x n

def Complete (a : K → Batch p) (L : Menu a n) (P : Ω → Prop) :=
  ∀ A, ∃ U, IsOpen U ∧ Dense U ∧
    ∀ x, p x ∈ U → Fits a A x → P x → ∃ j, Hits (L j) x

omit [Fintype K] in
lemma Complete.weaken {L : Menu a n} {P Q : Ω → Prop} (h : Complete a L P)
    (hk : ∀ x, Q x → P x) : Complete a L Q := by
  intro A
  obtain ⟨U,ho,hd,hu⟩ := h A
  exact ⟨U,ho,hd,fun x hx hf hq => hu x hx hf (hk x hq)⟩

theorem menu [Nonempty K] (a : K → Batch p) (n : ℕ) :
    ∃ L : Menu a n, Complete a L (Available a n) := by
  choose L hL using fun j : Fin 11 => canonical a j.val n
  refine ⟨L,fun A => ?_⟩
  choose U ho hd hu using fun j => hL j A
  refine ⟨⋂ j, U j,isOpen_iInter_of_finite ho,dense_iInter_of_isOpen ho hd,?_⟩
  rintro x hx hf ⟨⟨j,hj⟩,hb⟩
  exact ⟨j,hu j x (mem_iInter.mp hx j) hf ⟨hj,hb⟩⟩

omit [Fintype K] in
lemma LineChart.initial {C : LineChart a r n}
    {y : C.chart.State → ℝ} {c : Fin C.chart.count → germs 0}
    {φ : C.Map o} (h : C.chart.Solves y c φ) (j : K) :
    evaluate o (C.out φ j) = y (C.chart.old j) :=
  (move_value _ _).trans (congrFun h.2.1 (C.chart.old j))

end Parametric

end Heat.Helmholtz.Rational
