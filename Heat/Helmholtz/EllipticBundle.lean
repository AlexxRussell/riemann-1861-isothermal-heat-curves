module

public import Heat.Helmholtz.EllipticSection

@[expose] public section

/-! Analyticity of the differential and geometric operations on complex sections. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

open Singular (Ground Coherent Stalk)
open Recovery (Model Rows)

variable {P : Point → Prop} {u v w z : Section P} {A B : Vector P}
  {F : Stalk P} {X : ∀ p, P p → Model p}

lemma Bundle.add (ha : Bundle A) (hb : Bundle B) :
    Bundle (P:=P) fun p h => A p h + B p h := fun i => (ha i).add (hb i)

lemma Bundle.sub (ha : Bundle A) (hb : Bundle B) :
    Bundle (P:=P) fun p h => A p h - B p h := fun i => (ha i).sub (hb i)

lemma Bundle.smul (ha : Bundle A) (hu : Local u) :
    Bundle (P:=P) fun p h => u p h • A p h := fun i => hu.mul (ha i)

lemma Bundle.cross (ha : Bundle A) (hb : Bundle B) :
    Bundle (P:=P) fun p h => A p h ⨯₃ B p h := by
  intro i
  have ht (j k : Fin 3) := ((ha j).mul (hb k)).sub ((ha k).mul (hb j))
  fin_cases i
  · exact ht 1 2
  · exact ht 2 0
  exact ht 0 1

lemma Bundle.dot (ha : Bundle A) (hb : Bundle B) :
    Local (P:=P) fun p h => A p h ⬝ᵥ B p h := by
  simp only [dotProduct,Fin.sum_univ_three]
  exact (((ha 0).mul (hb 0)).add ((ha 1).mul (hb 1))).add ((ha 2).mul (hb 2))

lemma Bundle.move (ha : Bundle A) (hb : Bundle B) :
    Bundle (P:=P) fun p h => Elliptic.move (A p h) (B p h) :=
  fun i => ha.dot (hb i).grad

lemma Local.hess (hu : Local u) (ha : Bundle A) (hb : Bundle B) :
    Local (P:=P) fun p h => Elliptic.hess (u p h) (A p h) (B p h) :=
  (ha.move hu.grad).dot hb

end Heat.Helmholtz.Elliptic
