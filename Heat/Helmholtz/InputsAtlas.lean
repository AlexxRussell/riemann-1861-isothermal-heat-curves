module

public import Heat.Helmholtz.InputsChild

@[expose] public section

/-! A rational first-order system with distinguished axial derivatives has a finite atlas of free charts. -/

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

def Atlas (a : K → Batch p) (l : Fin 3) (n : ℕ)
    (Z : Finset (Poly (K × ℕ))) (L : Finset (Chart a l n)) :=
  ∀ x, Clean a l Z x → ∃ C ∈ L, C.Covers x

theorem atlas [Fintype K] (h : Determined a l b) :
    ∃ Z L, Atlas a l n Z L := by
  classical
  induction n generalizing K Ω with
  | zero =>
    obtain ⟨C,hC⟩ := principal h
    exact ⟨∅,{C},fun x _ => ⟨C,Finset.mem_singleton_self _,hC x (no_inputs a l b x)⟩⟩
  | succ n ih =>
    obtain ⟨C,hC⟩ := principal h
    obtain ⟨_,T,_,hT⟩ := partition a l b
    choose Z L hL using fun e : ↥T => ih (h.child e.val)
    let U (e : ↥T) := insert (gate b e.val)
      ((Z e).image (indexPoly (further b e.val.order)))
    let V (e : ↥T) := (L e).image rise
    refine ⟨Finset.univ.biUnion U,insert C (Finset.univ.biUnion V),fun x hx => ?_⟩
    rcases hT x with hf|⟨e,he,hs⟩
    · exact ⟨C,Finset.mem_insert_self _ _,hC x hf⟩
    let r : ↥T := ⟨e,he⟩
    have hi : ∀ q ∈ U r, q ∈ Finset.univ.biUnion U :=
      fun _ hq => Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,hq⟩
    have hr := regular hs hx (hi _ (Finset.mem_insert_self _ _))
    have hw := clean_child hx hr (Z r) (fun q hq => hi _ (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem _ hq)))
    obtain ⟨D,hD,hd⟩ := hL r ⟨x,hr⟩ hw
    exact ⟨rise D,Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨r,Finset.mem_univ _,Finset.mem_image_of_mem _ hD⟩),rise_covers D hd⟩

end Parametric

end Heat.Helmholtz.Rational
