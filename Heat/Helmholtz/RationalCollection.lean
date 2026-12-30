module

public import Heat.Helmholtz.RationalRead

@[expose] public section

/-! A collection of normalized charts, one at each mark. Drift constants and label jets may vary freely between charts. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

structure Collection (p : Ω → Point) where
  law : Ω → Law
  model : ∀ x, Model (p x)
  system : ∀ x, System (law x) (model x)

namespace Collection

def a (X : Collection p) : Batch p := fun x => (X.model x).a
def b (X : Collection p) : Batch p := fun x => (X.model x).b
def C (X : Collection p) (l r : ℕ) : Batch p := fun x => (X.model x).C l r
def D (X : Collection p) (l r : ℕ) : Batch p := fun x => (X.model x).D l r
def U (X : Collection p) (l r : ℕ) : Batch p := fun x => (X.model x).U l r
def V (X : Collection p) (l r : ℕ) : Batch p := fun x => (X.model x).V l r

lemma left (X : Collection p) :
    lap X.a = const p (fun x => (X.law x).aa)*X.a + const p (fun x => (X.law x).ab)*X.b :=
  funext fun x => (X.system x).lapA

lemma right (X : Collection p) :
    lap X.b = const p (fun x => (X.law x).ba)*X.a + const p (fun x => (X.law x).bb)*X.b :=
  funext fun x => (X.system x).lapB

lemma square (X : Collection p) : gram X.a X.a = X.C 0 0 + gram X.b X.b*X.U 0 0 := by
  funext x
  rw [gram_value,Pi.add_apply,Pi.mul_apply,gram_value]
  exact (X.system x).frame.first

lemma mixed (X : Collection p) : gram X.a X.b = X.D 0 0 + gram X.b X.b*X.V 0 0 := by
  funext x
  rw [gram_value,Pi.add_apply,Pi.mul_apply,gram_value]
  exact (X.system x).frame.mixed

lemma chartC (X : Collection p) : Chart X.a X.b X.C :=
  fun l r i => funext fun x => (X.system x).trackC l r i
lemma chartD (X : Collection p) : Chart X.a X.b X.D :=
  fun l r i => funext fun x => (X.system x).trackD l r i
lemma chartU (X : Collection p) : Chart X.a X.b X.U :=
  fun l r i => funext fun x => (X.system x).trackU l r i
lemma chartV (X : Collection p) : Chart X.a X.b X.V :=
  fun l r i => funext fun x => (X.system x).trackV l r i

end Collection

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {J : Type*} [Fintype J] {u : J → Batch p} {x : Ω} {v : J → ℝ}
  {H K : Fin 3 → Fin 3 → ℝ} {T U : Fin 3 → ℝ} {A B : Cube}

variable {X : Collection p}

structure Visible (s : I → Batch p) (n : ℕ) (X : Collection p) : Prop where
  left : Jet s 2 X.a
  right : Jet s 2 X.b
  aa : Known (readAt p) s (const p (fun x => (X.law x).aa))
  ab : Known (readAt p) s (const p (fun x => (X.law x).ab))
  ba : Known (readAt p) s (const p (fun x => (X.law x).ba))
  bb : Known (readAt p) s (const p (fun x => (X.law x).bb))
  C : Prefix s n X.C
  D : Prefix s n X.D
  U : Prefix s n X.U
  V : Prefix s n X.V

lemma Visible.lapA (h : Visible s n X) (ha : Jet s k X.a) (hb : Jet s k X.b) :
    Jet s k (lap X.a) := by
  rw [X.left]
  exact ((Jet.fixed h.aa (d_const _ _) _).mul ha).add ((Jet.fixed h.ab (d_const _ _) _).mul hb)

lemma Visible.lapB (h : Visible s n X) (ha : Jet s k X.a) (hb : Jet s k X.b) :
    Jet s k (lap X.b) := by
  rw [X.right]
  exact ((Jet.fixed h.ba (d_const _ _) _).mul ha).add ((Jet.fixed h.bb (d_const _ _) _).mul hb)

lemma Visible.label (h : Visible s 3 X) {F : ℕ → ℕ → Batch p}
    (hf : Chart X.a X.b F) (he : Prefix s 3 F) : Trace s u x v (F 0 0) 0 0 :=
  no_trace (hf.jet h.left h.right he 0 0 (by decide))
    (hf.lap_jet h.left h.right (h.lapA h.left h.right).down (h.lapB h.left h.right).down he)

end Heat.Helmholtz.Rational
