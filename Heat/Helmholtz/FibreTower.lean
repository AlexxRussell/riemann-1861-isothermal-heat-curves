module

public import Heat.Helmholtz.FibreAugment

@[expose] public section

/-! The algebraic tower consists of the marked state and every axial derivative of the two controls. -/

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

abbrev Index (K : Type) := (Bool × ℕ) ⊕ K

def tower (a : K → Batch p) (r : Bool → Batch p) (l : Fin 3) : Index K → Batch p :=
  Sum.elim (data l r) a

def testTower (a : K → Batch p) (r : Bool → Batch p) (l : Fin 3)
    (Y : Aux K → germs 0) (c : Bool → germs 0) : Index K → Batch (base p) :=
  tower (join a (Y ∘ core)) (join r c) l

lemma old_tower (a : K → Batch p) (r : Bool → Batch p) (l : Fin 3)
    (Y : Aux K → germs 0) (c : Bool → germs 0) :
    old p ∘ testTower a r l Y c = tower a r l := by
  funext j
  cases j with
  | inl j => exact congrFun (origin_old r c l) j
  | inr k => rfl

lemma test_tower (h : Lift L l y c Y) :
    extra p ∘ testTower a r l Y c = Sum.elim (readings l c) y := by
  funext j
  cases j with
  | inl j => exact congrFun (origin_extra r c l) j
  | inr k => exact h.start k

def together (L : Rule K) (a : K → Batch p) (r : Bool → Batch p) (l : Fin 3)
    (Y : Aux K → germs 0) := join (auxiliary L a r l) Y

lemma slab (h : Lift L l y c Y) (j : Slab K) :
    Known (readAt (base p)) (testTower a r l Y c) (together L a r l Y (.inl j)) := by
  rcases j with (k|b)|b
  · exact Known.coord (s:=testTower a r l Y c) (.inr k)
  · have he : together L a r l Y (control K b) = join r c b := by
      refine ext ?_ ?_
      · rfl
      exact h.reads b
    rw [show Sum.inl (Sum.inl (Sum.inr b)) = control K b from rfl,he]
    exact Known.coord (s:=testTower a r l Y c) (.inl (b,0))
  have he : together L a r l Y (Drive.speed K b) = d l (join r c b) := by
    refine ext ?_ ?_
    · rfl
    exact h.moves b
  rw [show Sum.inl (Sum.inr b) = Drive.speed K b from rfl,he]
  exact Known.coord (s:=testTower a r l Y c) (.inl (b,1))

lemma counted (h : Lift L l y c Y) (q : Poly (Slab K)) :
    Known (readAt (base p)) (testTower a r l Y c)
      (applyAt (together L a r l Y ∘ Sum.inl) q) :=
  keep_known (s:=together L a r l Y ∘ Sum.inl) (slab h) (.poly q)

end Fibre

end Heat.Helmholtz.Rational
