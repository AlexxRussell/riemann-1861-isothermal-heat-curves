module

public import Heat.Helmholtz.InputsLineChart

@[expose] public section

/-! A fixed sufficient tuple gives finitely many free charts with a common dense open domain. -/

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

lemma balanced (r : ℤ) {U : Set Point} (ho : IsOpen U) (hd : Dense U) :
    IsOpen (shear (-r) ⁻¹' U) ∧ Dense (shear (-r) ⁻¹' U) := by
  have hc (r : ℤ) : Continuous (shear r) :=
    continuous_iff_continuousAt.mpr fun x => (shear_analytic r x).continuousAt
  refine ⟨ho.preimage (hc _),fun x => mem_closure_iff.mpr ?_⟩
  intro V hv hx
  have ht : shear (-r) x ∈ shear r ⁻¹' V := by rwa [mem_preimage,shear_restore]
  obtain ⟨y,hy,he⟩ := mem_closure_iff.mp (hd _) _ (hv.preimage (hc _)) ht
  exact ⟨shear r y,hy,by rwa [mem_preimage,shear_cancel]⟩

lemma Fits.adapted {A : K → Scalar} (r : ℤ) {x : Ω'} (h : Fits a A (ρ x)) :
    Fits (adapt p ρ r ∘ a) (fun j => A j ∘ shear r) x :=
  fun j => move_shows (shear_restore _ _) (h j)

def Hits (L : Finset (LineChart a r n)) (x : Ω) :=
  ∃ C ∈ L, C.Recovers x

lemma line_atlas [Fintype K] (ρ : Ω' → Ω)
    (h : Determined (adapt p ρ r ∘ a) 0 b) :
    ∃ L : Finset (LineChart a r n), ∀ A, ∃ U, IsOpen U ∧ Dense U ∧
      ∀ x, p (ρ x) ∈ U → Fits a A (ρ x) → Hits L (ρ x) := by
  classical
  obtain ⟨Z,L,hL⟩ := atlas h
  let f := fun C : Chart (adapt p ρ r ∘ a) 0 n => (⟨Ω',ρ,C⟩ : LineChart a r n)
  refine ⟨L.image f,fun A => ?_⟩
  obtain ⟨U,ho,hd,hu⟩ := hL.exact (fun j => A j ∘ shear r)
  refine ⟨_,(balanced r ho hd).1,(balanced r ho hd).2,fun x hx hf => ?_⟩
  obtain ⟨C,hC,hc⟩ := hu x hx (hf.adapted r)
  exact ⟨f C,Finset.mem_image_of_mem _ hC,LineChart.recover (C:=f C) hc⟩

end Parametric

end Heat.Helmholtz.Rational
