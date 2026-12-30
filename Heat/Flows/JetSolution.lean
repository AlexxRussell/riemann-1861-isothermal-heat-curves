module

public import Heat.Flows.JetRecord

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace JetSpace
open Thermal FiniteHeat Snapshot TopologicalSpace

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}
    {x : Point} {t : ℝ} {ho : IsOpen B} {hi : IsOpen I}


namespace Equations
variable {F : Ambient B I} (h : Equations E F)
include h

lemma coord (l : Word) (ht : t ∈ I) (hx : x ∈ B) (i : Fin 3) :
    coordinate i (recover (F l) t) x = recover (F (i::l)) t x := by
  have hd := h.dx l t ht x hx
  refine (partial_at hd.differentiableAt i).deriv.trans ?_
  rw [hd.fderiv,recover_mem _ ht hx,
    recover_mem _ ht hx]
  change rows (fun j => F (j::l) (⟨t,ht⟩,⟨x,hx⟩)) (Pi.single i 1) = _
  simp [rows_apply]

lemma recorded (ho : IsOpen B) : Recorded F (recover (F [])) := by
  intro l t ht
  induction l with
  | nil => exact fun _ _ => rfl
  | cons i l ih =>
    intro y hy
    rw [←h.coord l ht hy]
    exact coord_congr (ih.eventuallyEq_of_mem (ho.mem_nhds hy)) i

lemma smooth (ho : IsOpen B) (ht : t ∈ I) (n : ℕ) (l : Word) :
    ContDiffOn ℝ n (recover (F l) t) B := by
  induction n generalizing l with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ hx => (h.dx l t ht _ hx).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen ho]
    refine ⟨fun _ hx => (h.dx l t ht _ hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
    have hh : ContDiffOn ℝ n (fun y i => recover (F (i::l)) t y) B :=
      contDiffOn_pi.mpr (fun i => ih (i::l))
    apply (rows.toContinuousLinearMap.contDiff.comp_contDiffOn hh).congr
    intro y hy
    rw [(h.dx l _ ht _ hy).fderiv,recover_mem _ ht hy]
    simp only [Function.comp_apply]
    have he (i : Fin 3) := recover_mem (F (i::l)) ht hy
    simp_rw [he]
    rfl

theorem solution (ho : IsOpen B) (hi : IsOpen I) : solves B E I (recover (F [])) := by
  have hr := h.recorded ho
  refine ⟨⟨?_,fun _ ht _ hx => recover_cont ho hi _ ht hx,?_,?_⟩,h.desc⟩
  · intro t ht x hx
    have hd := h.dt [] t ht x hx
    rw [hr.temporal ht hx] at hd
    exact ⟨(h.smooth ho ht 2 []).contDiffAt (ho.mem_nhds hx),hd⟩
  · intro t ht x hx i
    apply (recover_cont ho hi (F [i]) ht hx).congr
    filter_upwards [(hi.prod ho).mem_nhds (show (t,x) ∈ I ×ˢ B from ⟨ht,hx⟩)] with z hz
    exact (h.coord [] hz.1 hz.2 i).symm
  intro t ht x hx
  apply (recover_cont ho hi (temporal F []) ht hx).congr
  filter_upwards [(hi.prod ho).mem_nhds (show (t,x) ∈ I ×ˢ B from ⟨ht,hx⟩)] with z hz
  exact hr.temporal hz.1 hz.2 []

end Equations

end JetSpace
end Heat.Flows
