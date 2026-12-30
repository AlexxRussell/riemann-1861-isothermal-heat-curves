module

public import Heat.Helmholtz.InputsDisplay

@[expose] public section

/-! A finite-valued correspondence of axial data has clean charts on a dense open set. -/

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

abbrev Options (K : Type) := Point → Set (K × ℕ → ℝ)

def Matches (a : K → Batch p) (l : Fin 3) (T : Options K) (x : Ω) :=
  ∃ A, Fits a A x ∧ ∀ᶠ y in 𝓝 (p x), (fun j => readings A l j y) ∈ T y

def Safe (a : K → Batch p) (l : Fin 3) (T : Options K) (Z : Finset (Poly (K × ℕ)))
    (o : Point) :=
  ∀ x, p x = o → Matches a l T x → Clean a l Z x

lemma safety (a : K → Batch p) (l : Fin 3) (T : Options K) (ht : ∀ o, (T o).Finite)
    (Z : Finset (Poly (K × ℕ))) :
    ∀ᶠ o in residual Point, ∀ᶠ y in 𝓝 o, Safe a l T Z y := by
  let V (q : Poly (K × ℕ)) (o : Point) := (fun u => applyAt u q) '' T o
  have hh : ∀ᶠ o in residual Point, ∀ᶠ y in 𝓝 o, ∀ q : ↥Z, Fibre.Clear (V q.val) y := by
    simp only [eventually_all]
    exact fun q => Fibre.clears fun y => (ht y).image _
  filter_upwards [hh] with o ho
  filter_upwards [ho] with y hy x hx hm q hq he
  subst y
  obtain ⟨A,hA,ha⟩ := hm
  obtain ⟨hu,hh⟩ := hA.test l q
  rw [←hh]
  apply (Null.zero_iff hu).mpr
  apply hy ⟨q,hq⟩ _ ⟨hu,?_⟩ ((hA.test l q).here.symm.trans he)
  filter_upwards [ha] with y hv
  exact ⟨_,hv,(map_applyAt (Pi.evalRingHom (fun _ : Point => ℝ) y) (readings A l) q).symm⟩

end Parametric

end Heat.Helmholtz.Rational
