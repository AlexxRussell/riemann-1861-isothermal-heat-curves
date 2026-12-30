module

public import Heat.Helmholtz.InputsUndo

@[expose] public section

/-! Recover a differential-algebra homomorphism on the original unsheared coordinates. -/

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

open Realize (Invariant algebra coord invariant_of)
variable {u : I → Batch (shear (-r) ∘ p ∘ ρ)}
  {φ : Transfer u (shear (-r) o)} {U : germs (shear (-r) o)}

def allD (a : K → Batch p) (j : K × List (Fin 3)) :=
  j.2.foldr d (a j.1)

lemma allD_closed (a : K → Batch p) : Invariant (allD a) :=
  invariant_of (fun i j => coord _ (j.1,i :: j.2))

def Supports (a : K → Batch p) (_φ : Transfer u (shear (-r) o)) :=
  ∀ j, adapt p ρ r (a j) ∈ algebra u

lemma Supports.mapped (ha : Supports a φ) (w : algebra (allD a)) :
    adapt p ρ r w.val ∈ algebra u := by
  have hm (j) : adapt p ρ r (allD a j) ∈ algebra u := by
    rcases j with ⟨j,t⟩
    induction t with
    | nil => exact ha j
    | cons i t ih =>
      have hv : Send φ (adapt p ρ r (allD a (j,t))) (φ.map ⟨_,ih⟩) := ⟨ih,rfl⟩
      obtain ⟨_,⟨h,_⟩,_⟩ := undo_grad hv i
      exact h
  obtain ⟨q,hq⟩ := w.property
  rw [←hq,map_applyAt]
  exact Realize.polynomial_mem _ (t:=adapt p ρ r ∘ allD a) hm _

def Supports.hom (ha : Supports a φ) : algebra (allD a) →+* algebra u :=
  ((adapt p ρ r).comp (algebra _).subtype).codRestrict _ ha.mapped

def Supports.out (ha : Supports a φ) : Transfer (allD a) o where
  invariant := allD_closed _
  map := (undo o r).comp (φ.map.comp ha.hom)
  deriv := by
    intro i w
    have hv : Send φ (adapt p ρ r w.val) (φ.map (ha.hom w)) := ⟨ha.mapped w,rfl⟩
    obtain ⟨V,hV,h⟩ := undo_grad hv i
    exact h.trans (congrArg (undo o r) (hV.eq (show Send φ (adapt p ρ r (d i w.val))
      (φ.map (ha.hom ⟨d i w.val,allD_closed a i _ w.property⟩)) from
      ⟨ha.mapped ⟨d i w.val,allD_closed a i _ w.property⟩,rfl⟩) rfl))

lemma Supports.sends (ha : Supports a φ) (j : K) (h : Send φ (adapt p ρ r (a j)) U) :
    Send ha.out (a j) (undo o r U) :=
  ⟨coord (allD a) (j,[]),congrArg (undo o r) ((show Send φ (adapt p ρ r (a j))
    (φ.map (ha.hom (Realize.gen (allD a) (j,[])))) from ⟨ha j,rfl⟩).eq h rfl)⟩

end Parametric

end Heat.Helmholtz.Rational
