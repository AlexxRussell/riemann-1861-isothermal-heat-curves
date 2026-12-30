module

public import Heat.Helmholtz.InputsPivot

@[expose] public section

/-! Extend the state by a finite axial prefix of the inputs. -/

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

def extent (a : K → Batch p) (l : Fin 3) (b : Fin n → K) (m : ℕ) :=
  start m (tower a l b)

lemma carries_joined : Carries (extent a l b m) (joined a l b) := by
  rintro (j|j)
  · exact Known.coord (Sum.inl j)
  exact Known.coord (s:=extent a l b m) (Sum.inr (0,j))

lemma carries_extent (h : k ≤ m) :
    Carries (extent a l b m) (extent a l b k) := by
  rintro (j|⟨j,r⟩)
  · exact Known.coord (Sum.inl j)
  exact Known.coord (s:=extent a l b m) (Sum.inr (⟨j.val,by omega⟩,r))

lemma carries_state : Carries (joined a l b) a :=
  fun j => Known.coord (Sum.inl j)

lemma carries_trans {u : K → Batch p} (h : Carries t s) (h' : Carries s u) :
    Carries t u := fun j => keep_known h (h' j)

lemma extent_axial (h : Determined a l b) (hm : k < m) (j : Prefix K n k) :
    Known (readAt p) (extent a l b m) (d l (extent a l b k j)) := by
  rcases j with j|⟨j,r⟩
  · exact keep_known carries_joined (h l j)
  change Known _ _ (d l (data l (inputs a l b) (r,j.val)))
  rw [←data_succ]
  exact Known.coord (s:=extent a l b m) (Sum.inr (⟨j.val+1,by omega⟩,r))

lemma Determined.through (h : Determined a l b) (i : Fin 3) (j : K) (k : ℕ) :
    Known (readAt p) (extent a l b k) ((d l)^[k] (d i (a j))) := by
  induction k with
  | zero => exact keep_known carries_joined (h i j)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact transfer_diff (carries_extent k.le_succ) (extent_axial h k.lt_succ_self) ih

end Parametric

end Heat.Helmholtz.Rational
