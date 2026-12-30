module

public import Heat.Flows.FieldRows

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

open Reduced.Flat
variable {r s : PolyRow} {a b : GermRow p} {T : PolyMatrix} {V : GermTable p}


variable {S : PolyMatrix} {W : GermTable p}


def direction : Bool → Labels := fun b => if b then e₂ else e₁

def obstruction (T S : PolyMatrix) (i : Fin 4) : PolyRow :=
  move e₁ T (S i) - move e₂ S (T i)

def curvature (V W : GermTable p) (i : Fin 4) : GermRow p :=
  act e₁ V (W i) - act e₂ W (V i)

def extend (T S : PolyMatrix) : Words → PolyRow
  | [] => obstruction T S 3
  | b :: w => move (direction b) (if b then S else T) (extend T S w)

def extendG (V W : GermTable p) : Words → GermRow p
  | [] => curvature V W 3
  | b :: w => act (direction b) (if b then W else V) (extendG V W w)

def rowField (T S : PolyMatrix) : Rows := fun q w => point (extend T S w) q

lemma Entries.sub (h : Entries p r a) (k : Entries p s b) : Entries p (r-s) (a-b) :=
  fun _ => (h _).sub (k _)

lemma obstruct (h : Coeffs p T V) (k : Coeffs p S W) (i) :
    Entries p (obstruction T S i) (curvature V W i) :=
  ((k i).move_row h e₁).sub ((h i).move_row k e₂)

lemma extend_entries (h : Coeffs p T V) (k : Coeffs p S W) (w) :
    Entries p (extend T S w) (extendG V W w) := by
  induction w with
  | nil => exact obstruct h k _
  | cons b w ih =>
    cases b
    · exact ih.move_row h e₁
    exact ih.move_row k e₂

lemma closed (h : Coeffs p T V) (k : Coeffs p S W) : ClosedAt (rowField T S) p := by
  intro t
  refine ⟨fun w => localRow (extendG V W w) t,
    fun b => localTable (if b then W else V) t,direction,
    fun w => (extend_entries h k w).shows t,fun b w => ?_⟩
  exact act_eval (direction b) (if b then W else V) (extendG V W w) t

end Field
end Spectral
end Heat.Flows
