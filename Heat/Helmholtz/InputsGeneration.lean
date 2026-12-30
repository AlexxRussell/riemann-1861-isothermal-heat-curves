module

public import Heat.Helmholtz.InputsOrdinary

@[expose] public section

/-! Finite unrestricted analytic line charts cover every finite-valued family of solutions on dense open sets. -/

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

variable {Z : Finset (Poly (K × ℕ))} {L : Finset (Chart a l n)}

def Covers (L : Finset (Chart a l n)) (T : Options K) (o : Point) :=
  ∀ x, p x = o → Matches a l T x → ∃ C ∈ L, C.Covers x

lemma Atlas.dense (h : Atlas a l n Z L) (T : Options K) (ht : ∀ o, (T o).Finite) :
    ∀ᶠ o in residual Point, ∀ᶠ y in 𝓝 o, Covers L T y := by
  filter_upwards [safety a l T ht Z] with o ho
  filter_upwards [ho] with y hy x hx hm
  exact h _ (hy x hx hm)

def Generates (L : Finset (Chart a l n)) (T : Options K) (o : Point) :=
  ∀ x, p x = o → Matches a l T x → ∃ C ∈ L, ∃ y c, ∃ φ : C.Map (p x),
    C.Solves y c φ ∧ C.output φ = fun j => a j x

theorem Atlas.generates (h : Atlas a l n Z L) (T : Options K) (ht : ∀ o, (T o).Finite) :
    ∃ U, IsOpen U ∧ Dense U ∧ ∀ o ∈ U, Generates L T o := by
  let U := interior {o | Covers L T o}
  have hd : Dense U :=
    dense_of_mem_residual ((h.dense T ht).mono fun _ hx => mem_interior_iff_mem_nhds.mpr hx)
  refine ⟨U,isOpen_interior,hd,fun o ho x hx hm => ?_⟩
  have hc : Covers L T o := interior_subset ho
  obtain ⟨C,hC,he⟩ := hc x hx hm
  exact ⟨C,hC,Chart.recover he⟩

theorem Atlas.exact (h : Atlas a l n Z L) (A : K → Scalar) :
    ∃ U, IsOpen U ∧ Dense U ∧ ∀ x, p x ∈ U → Fits a A x → ∃ C ∈ L, C.Covers x := by
  let T : Options K := fun y => {fun j => readings A l j y}
  let U := interior {o | Covers L T o}
  have hd : Dense U := dense_of_mem_residual
    ((h.dense T fun _ => finite_singleton _).mono fun _ hx => mem_interior_iff_mem_nhds.mpr hx)
  refine ⟨U,isOpen_interior,hd,fun x hx hf => ?_⟩
  have hc : Covers L T (p x) := interior_subset hx
  exact hc x rfl ⟨A,hf,Eventually.of_forall fun _ => rfl⟩

end Parametric

end Heat.Helmholtz.Rational
