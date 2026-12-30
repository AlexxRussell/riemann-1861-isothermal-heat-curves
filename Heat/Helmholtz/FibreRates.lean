module

public import Heat.Helmholtz.FibreTower

@[expose] public section

/-! The auxiliary reciprocals and the axial state rates obey common rational formulas even on a trial line. -/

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

open Ray (Records Rule Aux Plane Slab auxiliary prolong couple)
open Drive (core control speed Lift)
variable {K : Type} {L : Rule K} {a : K → Batch p} {r : Bool → Batch p}
  {y : K → ℝ} {c : Bool → germs 0} {Y : Aux K → germs 0} {o : Point}

lemma reciprocal (hr : Records L a r l) (h : Lift L l y c Y) (i j) :
    applyAt (together L a r l Y ∘ Sum.inl) (L.den i j) *
      together L a r l Y (.inr (i,j)) = 1 := by
  apply ext
  · rw [map_mul,map_applyAt,map_one]
    exact hr.inv i j
  rw [map_mul,map_applyAt,map_one]
  exact h.inverse i j

lemma auxiliary_known (hr : Records L a r l) (h : Lift L l y c Y) (j : Aux K) :
    Known (readAt (base p)) (testTower a r l Y c) (together L a r l Y j) := by
  rcases j with j|⟨i,j⟩
  · exact slab h j
  have he := reciprocal hr h i j
  apply (counted h (L.den i j)).cancel _ _
  · intro x
    have hh := congrArg (readAt (base p) x) he
    rw [map_mul,map_one] at hh
    exact left_ne_zero_of_mul_eq_one hh
  rw [he]
  exact .one

lemma common_rates (hr : Records L a r l) (h : Lift L l y c Y) (j : K) :
    d l (join a (Y ∘ core) j) =
    together L a r l Y (.inr (l,.inl j)) *
      applyAt (together L a r l Y ∘ Sum.inl) (L.num l (.inl j)) := by
  apply ext
  · rw [map_mul,map_applyAt]
    change d l (couple a r (.inl j)) =
      auxiliary L a r l (.inr (l,.inl j)) * applyAt (prolong a r l) (L.num l (.inl j))
    rw [←(hr l (.inl j)).2,←mul_assoc,mul_comm _ (applyAt _ _),hr.inv,one_mul]
  rw [map_mul,map_applyAt]
  exact h.deriv j

lemma tower_step (hr : Records L a r l) (h : Lift L l y c Y) (j : Index K) :
    Known (readAt (base p)) (testTower a r l Y c) (d l (testTower a r l Y c j)) := by
  rcases j with ⟨b,m⟩|j
  · rw [testTower,tower,Sum.elim_inl,←data_succ]
    exact Known.coord (s:=testTower a r l Y c) (.inl (b,m+1))
  change Known _ _ (d l (join a (Y ∘ core) j))
  rw [common_rates hr h]
  exact (auxiliary_known hr h _).mul (counted h _)

end Fibre

end Heat.Helmholtz.Rational
