module

public import Heat.Helmholtz.InputsDecision

@[expose] public section

/-! Adding first derivatives to the recorded state raises every rational jet by one order. -/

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

lemma first_order (h : Jet a m f) : Jet (field a) (m+1) f := by
  have h₁ : Carries (field a) a :=
    fun j => Known.coord (s:=field a) (Sum.inl j)
  have h₂ (i j) : Known (readAt p) (field a) (d i (a j)) :=
    Known.coord (s:=field a) (Sum.inr (i,j))
  induction m generalizing f with
  | zero => exact Jet.up (keep_known h₁ h.base) fun i => transfer_diff h₁ (h₂ i) h.base
  | succ m ih => exact Jet.up (keep_known h₁ h.base) fun i => ih (h.lower i)

def GeneratesGuarded (a : K → Batch p) (L : Menu a n) (P : Poly (FirstOrder K))
    (S : Ω → Prop) :=
  ∀ A, ∃ U, IsOpen U ∧ Dense U ∧ ∀ x, p x ∈ U → Fits a A x → S x →
    ∃ j, ∃ C ∈ L j, ∃ z v, ∃ ψ : C.Map (p x),
      C.Passes P z v ∧ C.chart.Solves z v ψ ∧ C.out ψ = fun i => a i x

lemma Complete.guarded {P : Poly (FirstOrder K)} {L : Menu a n} {S : Ω → Prop}
    (h : Complete a L S) {test : Ray.Test K} (hg : Certifies a test P) :
    GeneratesGuarded a L P S := by
  intro A
  obtain ⟨U,ho,hd,hu⟩ := h A
  refine ⟨U,ho,hd,fun x hx hf hs => ?_⟩
  obtain ⟨j,C,hC,z,v,ψ,hψ,he⟩ := hu x hx hf hs
  refine ⟨j,C,hC,z,v,ψ,?_,hψ,he⟩
  rw [LineChart.test hψ,he]
  exact hg.initial x

end Parametric

end Heat.Helmholtz.Rational
