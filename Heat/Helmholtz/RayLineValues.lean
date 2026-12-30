module

public import Heat.Helmholtz.RayUnivariate

@[expose] public section

/-! The axial differential equations are the polynomial relations on the full axial data ring. -/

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


def restrictMap (φ : DataRing l a →+* germs o) : K → germs 0 :=
  restriction o l ∘ sectionAt φ

lemma Extends.restricted (hφ : Extends h y φ) :
    derivatives (ordinary 0 l) (restrictMap φ) =
      (restriction o l ∘ φ) ∘ gen (data l a) := by
  funext ⟨j,n⟩
  induction n with
  | zero => rfl
  | succ n ih =>
    change (ordinary 0 l).act^[n+1] (restrictMap φ j) = restriction o l (φ (gen _ (j,n+1)))
    rw [Function.iterate_succ_apply']
    change Line.grad (derivatives (ordinary 0 l) (restrictMap φ) (j,n)) l = _
    rw [ih,Function.comp_apply,Function.comp_apply,restrict_axis,hφ.2.deriv]
    have hh : (h.invariant.space ((evaluate o).comp φ)).D l (gen (data l a) (j,n)) =
        gen (data l a) (j,n+1) := Subtype.ext (data_succ _ _ _ _).symm
    rw [hh]

lemma Extends.readings_eq (hφ : Extends h y φ) : readings l (restrictMap φ) = y := by
  rw [readings,hφ.restricted]
  funext j
  exact (restrict_value l _).trans (hφ.1 j)

def Equations (l : Fin 3) (a : K → Batch p) : Set (Poly (K × ℕ)) :=
  {q | applyAt (data l a) q = 0}

lemma Extends.identities (hφ : Extends h y φ) :
    ∀ q ∈ Equations l a, applyAt (derivatives (ordinary 0 l) (restrictMap φ)) q = 0 := by
  intro q hq
  have hh : applyAt (gen (data l a)) q = 0 := Subtype.ext ((Realize.gen_apply _ _).trans hq)
  rw [hφ.restricted]
  change applyAt (((restriction o l).comp φ) ∘ gen (data l a)) q = 0
  rw [←map_applyAt,hh,map_zero]

end Ray

end Heat.Helmholtz.Rational
