module

public import Heat.Helmholtz.InputsOrderLift

@[expose] public section

/-! Auxiliary highest derivatives can make additional linear relations visible. -/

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

open Module (finrank)

abbrev Extended (K J : Type) := Ends K ⊕ J

def augmented (a : K → Batch p) (u : J → Batch p) : Extended K J → Batch p :=
  Sum.elim (slopes a) u

def sensor (r : ℤ) (K J : Type) : Sensors K (Extended K J) := fun j =>
  LinearMap.proj (.inl (0,j)) + (r:ℝ) • LinearMap.proj (.inl (1,j))

lemma augmented_lead (a : K → Batch p) (u : J → Batch p) :
    Leads a (augmented a u) :=
  fun i j => Known.coord (s:=Sum.elim a (augmented a u)) (Sum.inr (.inl (i,j)))

variable [Fintype K] [Fintype J]

lemma sensor_measures (a : K → Batch p) (u : J → Batch p) (r : ℤ) :
    Measures a (augmented a u) (Tilt a r) (fun _ => sensor r K J) := by
  intro x v _ j
  have hh := ((Lead.variable (τ:=readAt p) (s:=a) (x:=x) (v:=v)
    (u:=augmented a u) (.inl (1,j))).left (known_integer a r))
  rw [map_intCast] at hh
  exact (Lead.variable (u:=augmented a u) (.inl (0,j))).add hh

abbrev SpacePlus (a : K → Batch p) (u : J → Batch p) (x : Ω) :=
  variations a (augmented a u) x

def AvailablePlus (a : K → Batch p) (u : J → Batch p) (n : ℕ) (x : Ω) :=
  (∃ j : Fin 11, Sees (SpacePlus a u x) (sensor j.val K J)) ∧
  finrank ℝ (SpacePlus a u x) ≤ n

theorem menu_plus [Nonempty K] (a : K → Batch p) (u : J → Batch p) (n : ℕ) :
    ∃ L : Menu a n, Complete a L (AvailablePlus a u n) := by
  choose L hL using fun j : Fin 11 =>
    by_dimension (augmented_lead a u) (sensor_measures a u j.val) n
  refine ⟨L,fun A => ?_⟩
  choose U ho hd hu using fun j => hL j A
  refine ⟨⋂ j, U j,isOpen_iInter_of_finite ho,dense_iInter_of_isOpen ho hd,?_⟩
  rintro x hx hf ⟨⟨j,hj⟩,hb⟩
  exact ⟨j,hu j x (mem_iInter.mp hx j) hf ⟨hj,hb⟩⟩

end Parametric

end Heat.Helmholtz.Rational
