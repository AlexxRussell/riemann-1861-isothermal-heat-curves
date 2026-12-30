module

public import Heat.Helmholtz.InputsExtend

@[expose] public section

/-! For a simple constraint all but one top derivative suffice. -/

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

def Test.remaining (e : Test K (n+1)) : Fin n → Prefix K (n+1) e.order :=
  tip _ ∘ e.side.succAbove

def Test.extended (e : Test K (n+1)) (a : K → Batch p) (l : Fin 3) (v : Fin (n+1) → K) :=
  joined (extent a l v e.order) l e.remaining

lemma Test.except (h : Determined a l v) (e : Test K (n+1))
    (j : Prefix K (n+1) e.order) (hj : j ≠ tip _ e.side) :
    Known (readAt p) (e.extended a l v) (d l (extent a l v e.order j)) := by
  rcases j with j|⟨j,r⟩
  · exact keep_known (carries_trans carries_state carries_joined) (h l j)
  by_cases ht : j.val = e.order
  · have hj' : j = Fin.last e.order := Fin.ext ht
    subst j
    have hs : r ≠ e.side := fun he => hj (by rw [he];rfl)
    obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hs
    subst r
    exact Known.coord (Sum.inr k)
  change Known _ _ (d l (data l (inputs a l v) (r,j.val)))
  rw [←data_succ]
  exact Known.coord (s:=e.extended a l v) (Sum.inl (Sum.inr (⟨j.val+1,by omega⟩,r)))

def Active (e : Test K n) (a : K → Batch p) (l : Fin 3) (b : Fin n → K) :=
  applyAt (extent a l b e.order) e.poly = 0 ∧
    Good (readAt p) (applyAt (extent a l b e.order) e.slope)

lemma Active.axial (ha : Active e a l v) (h : Determined a l v)
    (j : Prefix K (n+1) e.order) :
    Known (readAt p) (e.extended a l v) (d l (extent a l v e.order j)) := by
  by_cases hj : j = tip _ e.side
  · subst j
    exact pivot carries_state (e.except h) ha.1 ha.2
  exact e.except h j hj

end Parametric

end Heat.Helmholtz.Rational
