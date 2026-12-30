module

public import Heat.Flows.FieldAlgebra

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


namespace Field
open Bivariate Heat.Helmholtz.Fiber.Order
open scoped Topology
variable {p q v : Labels}


abbrev PolyRow := Fin 4 → Family
abbrev PolyMatrix := Fin 4 → PolyRow
abbrev GermRow (p : Labels) := Fin 4 → Poly p
abbrev GermTable (p : Labels) := Fin 4 → GermRow p

def Entries (p : Labels) (r : PolyRow) (a : GermRow p) :=
  ∀ i, Presented p (r i) (a i)

def Coeffs (p : Labels) (T : PolyMatrix) (V : GermTable p) :=
  ∀ i, Entries p (T i) (V i)

def point (r : PolyRow) (q : Labels) : Vec := fun i => r i q

def localRow (a : GermRow p) (t : ℝ) : Reduced.Flat.Row p :=
  fun i => (a i).eval (scalar p t)

def localTable (V : GermTable p) (t : ℝ) : Reduced.Flat.Table p :=
  fun i => localRow (V i) t

def move (v : Labels) (T : PolyMatrix) (r : PolyRow) : PolyRow :=
  fun j => dir v (r j) + ∑ i, r i * T i j

def act (v : Labels) (V : GermTable p) (a : GermRow p) : GermRow p :=
  fun j => D v (a j) + ∑ i, a i * V i j

open Reduced.Flat
variable {r s : PolyRow} {a b : GermRow p} {T : PolyMatrix} {V : GermTable p}


lemma Entries.move_row (h : Entries p r a) (ht : Coeffs p T V) (v : Labels) :
    Entries p (move v T r) (act v V a) :=
  fun j => ((h j).next v).add (Presented.sum _ fun i => (h i).mul (ht i j))

lemma Entries.shows (h : Entries p r a) (t : ℝ) :
    Shows (localRow a t) (fun q => read t (point r q)) := by
  intro j
  rw [localRow,(h j).eval_germ]
  rfl

lemma act_eval (v : Labels) (V : GermTable p) (a : GermRow p) (t : ℝ) :
    localRow (act v V a) t = cov v (localTable V t) (localRow a t) := by
  funext j
  simp only [act,localRow,eval_add,eval_D,eval_finsetSum,eval_mul,
    cov,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,localTable]

end Field
end Spectral
end Heat.Flows
