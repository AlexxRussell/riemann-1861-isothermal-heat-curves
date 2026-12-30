module

public import Heat.Helmholtz.InputsJoint

@[expose] public section

/-! Every axial auxiliary derivative is rational in the initial state and the input jets. -/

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
variable {Ω : Type*} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

variable {L : Rule K n} {b : Fin n → K} {y : K → ℝ}
  {c : Fin n → germs 0} {Y Z : Aux K n → germs 0}

open Ray (Quasi DataRing Extends restrictMap readings sectionAt restriction restrict_axis
  restrict_value data data_succ)
variable {T : Aux K n → germs o}
  {φ ψ : DataRing l (auxiliary L a l b) →+* germs o}
  {w : Aux K n × ℕ → ℝ} {hL : Records L a l b}

open Fibre (base old trial extra join origin_old origin_extra)
open Ray (keep_known)

lemma reciprocal_eq (hr : Records L a l b) (h : Lift L l y c Y) (i j) :
    applyAt (together L a l b Y ∘ Sum.inl) (L.den i j) *
      together L a l b Y (.inr (i,j)) = 1 := by
  apply Fibre.ext
  · rw [map_mul,map_applyAt,map_one]
    exact hr.inv i j
  rw [map_mul,map_applyAt,map_one]
  exact h.inverse i j

lemma auxiliary_known (hr : Records L a l b) (h : Lift L l y c Y) (j : Aux K n) :
    Known (readAt (base p)) (combined a l b Y c) (together L a l b Y j) := by
  rcases j with j|⟨i,j⟩
  · exact slab h j
  have he := reciprocal_eq hr h i j
  apply (counted h (L.den i j)).cancel _ _
  · intro x
    have hh := congrArg (readAt (base p) x) he
    rw [map_mul,map_one] at hh
    exact left_ne_zero_of_mul_eq_one hh
  rw [he]
  exact .one

lemma common_rates (hr : Records L a l b) (h : Lift L l y c Y) (j : K) :
    d l (join a (Y ∘ core) j) =
    together L a l b Y (.inr (l,j)) *
      applyAt (together L a l b Y ∘ Sum.inl) (L.num l j) := by
  apply Fibre.ext
  · rw [map_mul,map_applyAt]
    exact hr.rate l j
  rw [map_mul,map_applyAt]
  exact h.deriv j

lemma tower_step (hr : Records L a l b) (h : Lift L l y c Y) (j : Index K n) :
    Known (readAt (base p)) (combined a l b Y c) (d l (combined a l b Y c j)) := by
  rcases j with ⟨i,m⟩|j
  · rw [combined,Sum.elim_inl,←data_succ]
    exact Known.coord (s:=combined a l b Y c) (.inl (i,m+1))
  change Known _ _ (d l (join a (Y ∘ core) j))
  rw [common_rates hr h]
  exact (auxiliary_known hr h _).mul (counted h _)

lemma consistent [Fintype K] (hr : Records L a l b) (h : Lift L l y c Y)
    (he : Compatible (tower a l b) (Sum.elim (readings l c) y)) :
    Ray.Consistent l (auxiliary L a l b) (readings l Y) := by
  refine ⟨?_,Ray.readings_factorial _ _⟩
  rw [←combined_old a l b Y c,←combined_trial (a:=a) (b:=b) h] at he
  rw [←origin_old (auxiliary L a l b) Y l,←origin_extra (auxiliary L a l b) Y l]
  apply Fibre.extend he
  rintro ⟨j,n⟩
  exact Fibre.iterate_known (tower_step hr h) (auxiliary_known hr h j) n

end Parametric

end Heat.Helmholtz.Rational
