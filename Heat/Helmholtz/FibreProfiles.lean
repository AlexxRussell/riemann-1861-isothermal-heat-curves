module

public import Heat.Helmholtz.FibreBranch

@[expose] public section

/-! The unmarked part of the reading table uses only derivatives of the three prescribed scalar functions. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
open Realize (Compatible ringAt)
open Ray (data data_succ readings keep_known)
variable {Ω : Type*} {I J : Type} {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {f g : Batch p} {n m : ℕ} {l : Fin 3}

variable {T : Point → Set ℝ} {o : Point} {G : Scalar} {z : ℝ}

open Null (atPoint diff)
variable {A B C : Scalar} {U V W : germs o}

open ScalarJet (GA Uses derivativeFamily)
open Heat.Helmholtz.Invertible (Tracks run bend Bin simple)
open Conic (RingC)
variable {H : Fin 3 → germs o} {S : Invertible.Sheet H} {ζ : GA o}
  {g : Point → ℂ} {i : Fin 3}

open Ray (Seed PairSeed Pattern Readout Extended Coordinate)
variable {t : Pattern} {R : Readout} {e : Test (Extended t)} {r : PairSeed t R}

structure Profiles where
  wave : Fin 3 → Scalar
  rates : Fin 3 → ℝ

variable {P : Profiles}

def Fits (P : Profiles) (s : Seed) :=
  P.rates = s.μ ∧ ∀ i, Shows (P.wave i) (s.wave i)

def atMixed (A : Scalar) (i j k : ℕ) :=
  (Helmholtz.D (axis 0))^[i] ((Helmholtz.D (axis 1))^[j] ((Helmholtz.D (axis 2))^[k] A))

lemma Shows.cart (h : Shows A U) (i j k : ℕ) : Shows (atMixed A i j k) (Ray.atCart U i j k) :=
  ((h.repeated 2 k).repeated 1 j).repeated 0 i

def faces (P : Profiles) : Coordinate 12 → Scalar
  | .inl i => fun _ => P.rates i
  | .inr (a,i,j) => if i.val+j.val ≤ 12 then atMixed (P.wave a) i j 0
    else atMixed (P.wave a) (12-i.val) (12-j.val) 1

lemma Fits.faces (h : Fits P r.seed) (j : Coordinate 12) :
    Shows (Fibre.faces P j) (read r (.inr (.inl j))) := by
  rw [read_entry]
  rcases j with j|⟨a,i,j⟩
  · rw [Fibre.faces,Ray.entries,h.1]
    exact Shows.constant _
  rw [Fibre.faces,Ray.entries]
  split <;> exact (h.2 a).cart _ _ _

def edge (P : Profiles) (R : Readout) (b : Bool) (j : ℕ) : Scalar :=
  (Helmholtz.D (axis R.along))^[12+j]
    (Helmholtz.D (axis (if b then R.side else R.along)) (P.wave R.mode))

lemma Fits.edge (h : Fits P r.seed) (b : Bool) (j : ℕ) :
    Shows (Fibre.edge P R b j) (read r (.inl (b,j))) := by
  rw [read_control]
  exact ((h.2 R.mode).step _).repeated _ _

end Fibre

end Heat.Helmholtz.Rational
