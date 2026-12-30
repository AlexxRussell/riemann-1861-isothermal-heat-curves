module

public import Heat.Helmholtz.RayChosen

@[expose] public section

/-! Each selected root is simple for one of the first three successive bend equations. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Conic (direction)
open ScalarJet (GA)
open Heat.Helmholtz.Invertible (bend Fails Valid Bin)
open Polynomial
variable {o : Point} {H : Fin 3 → germs o} {S : Invertible.Sheet H} {z : ℂ} {R : GA o}


def factor : Fin 3 → Bin o → Bin o :=
  ![id,fun P => P.derivative,fun P => P.derivative.derivative]

def Named (S : Invertible.Sheet H) (i : Fin 3) (R : GA o) :=
  (Invertible.order S.m S.l 1).eval R = 0 ∧
    (factor i (bend S.m S.l)).eval R = 0 ∧
    ScalarJet.read o ((factor i (bend S.m S.l)).derivative.eval R) ≠ 0

lemma named (hs : Valid S) (h : Invertible.Root S.m S.l z R) :
    ∃ i, Named S i R := by
  by_cases h1 : ((bend S.m S.l).map (ScalarJet.read o)).derivative.eval z = 0
  · by_cases h2 : ((bend S.m S.l).map (ScalarJet.read o)).derivative.derivative.eval z = 0
    · have h0 : ((bend S.m S.l).map (ScalarJet.read o)).eval z = 0 := by
        rw [←h.value,eval_map_apply,h.base,map_zero]
      refine ⟨2,h.next,h.second h1 h2,?_⟩
      rw [←eval_map_apply,←derivative_map,h.value]
      change (((bend S.m S.l).derivative.derivative.map (ScalarJet.read o)).derivative.eval z) ≠ 0
      rw [←derivative_map,←derivative_map]
      exact Invertible.last_derivative hs.bend_ne h0 h1 h2
    refine ⟨1,h.next,h.first h1,?_⟩
    rw [←eval_map_apply,←derivative_map,h.value]
    change (((bend S.m S.l).derivative.map (ScalarJet.read o)).derivative.eval z) ≠ 0
    rwa [←derivative_map]
  refine ⟨0,h.next,h.base,?_⟩
  rw [←eval_map_apply,←derivative_map,h.value]
  exact h1

abbrev Pattern := Σ d : Fin 7, Fin d.val → Fin 3

structure LabelsAt (S : Invertible.Sheet H) (t : Pattern) where
  root : Fin t.1.val → GA o
  mark : ∀ i, Named S (t.2 i) (root i)
  covers : ∀ z, Fails H (direction (some z)) → ∃ i, ScalarJet.read o (root i) = z

end Ray

end Heat.Helmholtz.Rational
