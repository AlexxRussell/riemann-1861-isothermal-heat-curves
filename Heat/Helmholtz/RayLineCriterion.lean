module

public import Heat.Helmholtz.RayLineValues

@[expose] public section

/-! A finite system of differential polynomial equations in analytic functions of one variable characterizes exactly the compatible line data. -/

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


def LineTest (l : Fin 3) (Y : K → germs 0) (P : Finset (Poly (K × ℕ))) :=
  ∀ q ∈ P, applyAt (derivatives (ordinary 0 l) Y) q = 0

lemma consistent_iff [Fintype K] (h : Quasi l a) (hy : ∀ i, Univariate l (Y i)) :
    Consistent l a (readings l Y) ↔
      ∀ q ∈ Equations l a, applyAt (derivatives (ordinary 0 l) Y) q = 0 := by
  constructor
  · intro hh
    obtain ⟨φ,hφ,_⟩ := (h.realize 0).mp hh
    have he := univariate_equal (Y:=restrictMap φ) (fun _ => restrict_univariate _ _)
      hy hφ.readings_eq
    rw [←he]
    exact hφ.identities
  intro he
  refine ⟨?_,readings_factorial _ _⟩
  intro q hq
  rw [readings,←map_applyAt,he q hq,map_zero]

lemma char_zero (o : Point) : CharZero (germs o) := by
  constructor
  intro n m he
  have hh := congrArg (evaluate o) he
  rw [map_natCast,map_natCast] at hh
  exact_mod_cast hh

theorem Quasi.finite [Fintype K] (h : Quasi l a) :
    ∃ P : Finset (Poly (K × ℕ)), ↑P ⊆ Equations l a ∧
      ∀ Y, (∀ i, Univariate l (Y i)) →
        (LineTest l Y P ↔ Consistent l a (readings l Y)) := by
  classical
  let := char_zero 0
  obtain ⟨P,hP⟩ := ODEBasis.finite_basis (ordinary 0 l) (Equations l a)
  refine ⟨P.image Subtype.val,?_,fun Y hy => ?_⟩
  · intro q hq
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hq
    exact p.property
  rw [consistent_iff h hy,←hP Y]
  simp [LineTest]

end Ray

end Heat.Helmholtz.Rational
