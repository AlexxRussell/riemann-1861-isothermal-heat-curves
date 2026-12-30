module

public import Heat.Helmholtz.RationalActual

@[expose] public section

/-! Uniform integer polynomials for the Cartesian vector fields. The equations are identities of analytic germs, including away from the chosen marks. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

open Recovery (ChartType Slots Indices)
variable {H : Family p}

variable {k : ChartType}

lemma applyAt_C {R : Type*} [CommRing R] (s : I → R) (n : ℤ) :
    applyAt s (MvPolynomial.C n) = (n : R) := by
  simpa only [RingHom.comp_apply,Int.cast_id] using map_intCast ((applyAt s).comp MvPolynomial.C) n

lemma map_applyAt {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (s : I → R) (q : Poly I) :
    φ (applyAt s q) = applyAt (φ ∘ s) q := by
  induction q using MvPolynomial.induction_on with
  | C n => rw [applyAt_C,applyAt_C,map_intCast]
  | add f g hf hg => rw [map_add,map_add,map_add,hf,hg]
  | mul_X f i hf => rw [map_mul,map_mul,map_mul,applyAt_X,applyAt_X,hf];rfl

lemma gather_apply (r : Ω → Record k) (x : Ω) (q : Poly Index) :
    applyAt (state (gather r)) q x = applyAt (r x).entries q := by
  let φ := Pi.evalRingHom (fun x => germs (r x).point) x
  have he : φ ∘ state (gather r) = (r x).entries := funext (gather_at r x)
  exact (map_applyAt φ (state (gather r)) q).trans (by rw [he])

structure SystemN (K : Type) where
  den : Fin 3 → K → Poly K
  num : Fin 3 → K → Poly K

abbrev System87 := SystemN Index

def Solves (L : System87) (R : Record k) :=
  ∀ i j, Line.evaluate R.point (applyAt R.entries (L.den i j)) ≠ 0 ∧
    applyAt R.entries (L.den i j)*Line.grad (R.entries j) i = applyAt R.entries (L.num i j)

theorem uniform {r : Ω → Record k} (h : Closed (gather r)) :
    ∃ L : System87, ∀ x, Solves L (r x) := by
  have step (i : Fin 3) (j : Index) :
      Known (readAt _) (state (gather r)) (d i (state (gather r) j)) :=
    (h j).lower i
  unfold Known at step
  choose D N hd hn using step
  refine ⟨⟨D,N⟩,fun x i j => ?_⟩
  change Line.evaluate _ (applyAt (r x).entries (D i j)) ≠ 0 ∧
    applyAt (r x).entries (D i j)*Line.grad ((r x).entries j) i = applyAt (r x).entries (N i j)
  rw [←gather_apply r x,←gather_apply r x (N i j),←gather_at]
  exact ⟨hd i j x,congrFun (hn i j) x⟩

theorem uniform_gate (k : ChartType) :
    ∃ L : System87, ∀ R : Record k, Recovery.Injective R.cover.model → Solves L R := by
  let J := {R : Record k // Recovery.Injective R.cover.model}
  let r : J → Record k := Subtype.val
  obtain ⟨L,hL⟩ := uniform (r:=r) (closed_of_gate fun x => x.property)
  exact ⟨L,fun R h => hL ⟨R,h⟩⟩

end Heat.Helmholtz.Rational
