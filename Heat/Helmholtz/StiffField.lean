module

public import Heat.Helmholtz.StiffData

@[expose] public section

/-! A closed rational first-order system on the fifty scalar slots. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

open Ray (cart atCart)
variable {D : Bundle p} {z : ComplexBatch p} {b : Bool}


def Admissible (D : Bundle p) (z : ComplexBatch p) :=
  ((∀ x, ScalarJet.Ordinary (D.eta x) (D.C x)) ∧ z = 0) ∨ ∃ b, Marked D z b

lemma control (h : Admissible D z) :
    Jet (state D z) 5 D.r ∧ Visible (state D z) D 9 ∧
      Jet (state D z) 1 (re z) ∧ Jet (state D z) 1 (im z) := by
  rcases h with ⟨ha,rfl⟩|⟨b,hm⟩
  · obtain ⟨hr,hx⟩ := apart (visible D 0) ha
    exact ⟨hr,hx,Jet.zero,Jet.zero⟩
  exact marked (visible D z) (reads D z) hm

theorem closed (h : Admissible D z) : Ray.Closed (state D z) := by
  obtain ⟨hr,hx,he,hi⟩ := control h
  rintro ((i|b)|a)
  · exact Jet.fixed (Known.coord (s:=state D z) (freq i)) (d_const _ _) _
  · exact Jet.fixed (Known.coord (s:=state D z) (shear b)) (d_const _ _) _
  rcases a with a|j|b|⟨⟩
  · exact cartesian (i:=a.1.val) (j:=a.2.1.val) (k:=a.2.2.val) (n:=1)
      (hr.le (by have := valid a;omega))
  · exact hx.tower (j:=j.val) (n:=1) (by decide) (by omega)
  · cases b
    · exact he
    exact hi
  exact hx.other.le (by decide : 1 ≤ 3)

theorem graph (h : Admissible D z) : ∃ L : SystemN Slot, Realize.Graph L (state D z) :=
  Ray.graph (closed h)

end Stiff

end Heat.Helmholtz.Rational
