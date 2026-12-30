module

public import Heat.Helmholtz.RayCoverage

@[expose] public section

/-! Cancellation at a regular divisor of the leading spatial variation. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}


lemma divide (h : Known (readAt p) s f) (hr : Good (readAt p) f)
    (k : Lead (readAt p) s u x v (f*g) 0) : Lead (readAt p) s u x v g 0 := by
  obtain ⟨a,b,ha,hb⟩ := h
  obtain ⟨c,W,hc,hW,he⟩ := k
  have hk : Good (readAt p) (applyAt s b) := hb ▸ ha.mul hr
  refine ⟨c*b,a • W,by rw [map_mul];exact hc.mul hk,?_,?_⟩
  · rw [form_smul,map_mul,←hb]
    convert (Known.poly a).mul hW using 1
    ring
  rw [form_smul,←he,mul_zero,mul_zero,mul_zero]

lemma Sense.jet (h : Sense s u x v (n+1) f F) : Jet s n f := by
  induction n generalizing f F with
  | zero => exact h.low
  | succ n ih => exact Jet.up h.low fun i => ih (h.grad i)

lemma Sense.change (h : Sense s u x v n f F) (he : F - G ∈ vanish (p x) n) :
    Sense s u x v n f G := by
  have he' := Line.eval_zero he
  rw [map_sub,sub_eq_zero] at he'
  induction n generalizing f F G with
  | zero => rw [Sense,←he'];exact h
  | succ n ih =>
    refine ⟨h.low,he'.symm.trans h.ev,fun i => ?_⟩
    have hj : Line.grad F i - Line.grad G i ∈ vanish (p x) n := by
      rw [←Pi.sub_apply,←Line.grad_sub]
      exact Line.lower he _
    apply ih (h.grad i) hj
    exact sub_eq_zero.mp ((map_sub _ _ _).symm.trans (Line.eval_zero hj))

def Steady (s : I → Batch p) (u : J → Batch p) (x : Ω) (v : J → ℝ)
    (n : ℕ) (f : Batch p) := Sense s u x v n f 0

lemma Sense.cancel (h : Sense s u x v (n+1) f F) (hr : Good (readAt p) f)
    (k : Sense s u x v (n+1) (f*g) (F*g x)) : Steady s u x v (n+1) g := by
  induction n generalizing g
  all_goals
    have hg := h.jet.cancel hr k.jet
    refine ⟨hg.base,map_zero _,fun i => ?_⟩
    rw [Line.grad,Line.diff_zero]
    have ht := (k.grad i).sub ((h.grad i).fixed hg)
    rw [d_mul,add_sub_cancel_left,Line.grad,Null.diff_mul,Line.grad,
      add_sub_cancel_left] at ht
  · rw [Sense,map_zero]
    rw [Sense,map_mul,h.ev,zero_mul] at ht
    exact divide h.low hr ht
  · rename_i n ih
    exact ih h.down ht

end Ray

end Heat.Helmholtz.Rational
