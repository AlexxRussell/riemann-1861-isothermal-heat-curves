module

public import Heat.Helmholtz.InputsAuxiliary

@[expose] public section

/-! Regular zeros of rational observables on any spatial display. -/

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

open Fibre (Shows Clear clears)
variable {A : K → Scalar}

lemma Fits.clear (h : Fits a A x) (q : Poly K)
    (hc : Fibre.Clear (fun y => {applyAt A q y}) (p x))
    (he : readAt p x (applyAt a q) = 0) : applyAt a q x = 0 := by
  have hh : Shows (applyAt A q) (pointAt p x (applyAt a q)) := by
    rw [map_applyAt]
    exact Shows.polynomial h _
  have hz := hh.here.symm.trans he
  obtain ⟨ha,he'⟩ := hh
  change pointAt p x (applyAt a q) = 0
  rw [←he',Null.zero_iff]
  exact hc _ ⟨ha,Eventually.of_forall fun _ => rfl⟩ hz

lemma rational_clear (A : K → Scalar) (hf : Known (readAt p) a f) :
    ∃ U, IsOpen U ∧ Dense U ∧
      ∀ x, p x ∈ U → Fits a A x → readAt p x f = 0 → f x = 0 := by
  obtain ⟨d,n,hd,hn⟩ := hf
  let T : Point → Set ℝ := fun y => {applyAt A n y}
  have hh := clears (T:=T) (fun _ => finite_singleton _)
  let U := interior {y | Fibre.Clear T y}
  have hu : Dense U :=
    dense_of_mem_residual (hh.mono fun _ hx => mem_interior_iff_mem_nhds.mpr hx)
  refine ⟨U,isOpen_interior,hu,fun x hx h he => ?_⟩
  have hz := h.clear n (interior_subset hx) (by rw [←hn,map_mul,he,mul_zero])
  have hd' : applyAt a d x ≠ 0 := by
    intro h₀
    apply hd x
    change evaluate (p x) (applyAt a d x) = 0
    rw [h₀,map_zero]
  rw [←hn,Pi.mul_apply] at hz
  exact (mul_eq_zero.mp hz).resolve_left hd'

end Parametric

end Heat.Helmholtz.Rational
