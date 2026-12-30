module

public import Heat.Helmholtz.InputsRemaining

@[expose] public section

/-! A simple constraint reduces the number of free analytic inputs by one. -/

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

variable {v : Fin (n+1) → K} {e : Test K (n+1)}

lemma Active.promote (ha : Active e a l v) (h : Determined a l v) :
    Determined (extent a l v e.order) l e.remaining := by
  rintro i (j|⟨j,r⟩)
  · exact keep_known (carries_trans carries_state carries_joined) (h i j)
  have hu := keep_known (carries_extent (Nat.le_of_lt_succ j.isLt)) (h.through i (v r) j.val)
  change Known _ _ (d i ((d l)^[j.val] (d l (a (v r)))))
  have he : Function.Commute (d i : Batch p → Batch p) (d l) := d_comm i l
  rw [he.iterate_right j.val _,d_comm,←Function.iterate_succ_apply,
    Function.iterate_succ_apply']
  exact transfer_diff carries_state (ha.axial h) hu

end Parametric

end Heat.Helmholtz.Rational
