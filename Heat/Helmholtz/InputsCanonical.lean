module

public import Heat.Helmholtz.InputsDimension

@[expose] public section

/-! Canonical leading arrays record one variation for every state derivative. -/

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

abbrev Ends (K : Type) := Fin 3 × K

def slopes (a : K → Batch p) (j : Ends K) := d j.1 (a j.2)

abbrev SpaceAt (a : K → Batch p) [Fintype K] (x : Ω) :=
  variations a (slopes a) x

def eye (r : ℤ) (K : Type) : Sensors K (Ends K) := fun j =>
  LinearMap.proj (0,j) + (r:ℝ) • LinearMap.proj (1,j)

lemma slopes_lead (a : K → Batch p) : Leads a (slopes a) :=
  fun i j => Known.coord (s:=Sum.elim a (slopes a)) (Sum.inr (i,j))

lemma observes [Fintype K] (a : K → Batch p) (r : ℤ) :
    Measures a (slopes a) (Tilt a r) (fun _ => eye r K) := by
  intro x v _ j
  have hh := ((Lead.variable (τ:=readAt p) (s:=a) (x:=x) (v:=v) (u:=slopes a) (1,j)).left
    (known_integer a r))
  rw [map_intCast] at hh
  exact (Lead.variable (u:=slopes a) (0,j)).add hh

variable [Fintype K]

def Injects (a : K → Batch p) (x : Ω) (r : ℤ) := Sees (SpaceAt a x) (eye r K)

open Module (finrank)

def Budget (a : K → Batch p) (x : Ω) (n : ℕ) := finrank ℝ (SpaceAt a x) ≤ n

theorem canonical [Nonempty K] (a : K → Batch p) (r : ℤ) (n : ℕ) :
    ∃ L : Finset (LineChart a r n), Ordinary a (fun x => Injects a x r ∧ Budget a x n) L :=
  by_dimension (slopes_lead a) (observes a r) n

end Parametric

end Heat.Helmholtz.Rational
