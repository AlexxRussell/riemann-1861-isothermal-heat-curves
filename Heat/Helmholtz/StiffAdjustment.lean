module

public import Heat.Helmholtz.StiffCoupling

@[expose] public section

/-! The fourth-order response of the second mode is the frozen gradient multiplier. -/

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

variable {D : Bundle p} {α : ℝ}

open ScalarJet (coupling weight pivot)
open Line (terms)
variable {A B H V : germs (p x)}


lemma change_of_metric (h : Visible s D k) (hw : Sense s u x v 4 D.W A) :
    Sense s u x v 4 D.b (D.divisor x * (D.X 2 x * A)) := by
  have hs := h.size
  have h₁ : Jet s 4 (const p D.sigma * D.X 0 - const p D.mu * D.r * D.X 1) :=
    ((Jet.fixed h.sigma (d_const _ _) 4).mul (h.tower le_rfl (by omega))).sub
      (((Jet.fixed h.mu (d_const _ _) 4).mul h.label).mul (h.tower le_rfl (by omega)))
  have hx := Ray.silent (u:=u) (x:=x) (v:=v) (h.tower (j:=2) (n:=4) le_rfl (by omega))
  have ht := (Ray.silent h.divisor).mul ((hx.mul hw).sub (Ray.silent h₁))
  rw [D.energy,add_sub_cancel_left,←mul_assoc,D.inverse,one_mul,zero_mul,zero_add,
    zero_mul,zero_add,sub_zero] at ht
  exact ht

lemma change_of_label (h : Visible s D k) (hr : Sense s u x v 5 D.r H)
    (hh : H ∈ vanish (p x) 4) :
    Sense s u x v 4 D.b (speed (D.C x) H) := by
  have hs := change_of_metric h (metric_displacement hr)
  rw [D.velocity] at hs
  exact hs.change (speed_order _ hh)

lemma change_of_drift (h : Visible s D k) (hr : Sense s u x v 5 D.r H)
    (hh : H ∈ vanish (p x) 4) (hl : Line.lap H = 0) :
    Graded s u x v 2 5 D.r (corrected (D.C x) (D.eta x) H) := by
  have hb := change_of_label h hr hh
  have hg := Ray.grade h.other D.wave h.nu hb (speed_lap _ hl) 1
  refine ⟨hr.change ?_,?_⟩
  · rw [←neg_sub]
    exact neg_mem (corrected_order _ _ hh)
  change Graded s u x v 1 4 (lap D.r) _
  rw [D.drift,corrected_lap _ _ hl]
  have hp := silent_product (const_grade h.mu) (blank (u:=u) (x:=x) (v:=v) h).short (by decide)
  have he := hp.add ((const_grade h.eta).prod hg (by decide))
  rw [zero_mul,zero_add,zero_add] at he
  exact he

end Stiff

end Heat.Helmholtz.Rational
