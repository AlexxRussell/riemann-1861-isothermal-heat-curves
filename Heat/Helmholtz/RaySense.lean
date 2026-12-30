module

public import Heat.Helmholtz.RealizeLocal
public import Heat.Helmholtz.WaveGlobal

@[expose] public section

/-! For a probe of the unknown derivatives, the leading variation is a homogeneous tangent jet. All lower variations vanish. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

def Sense (s : I → Batch p) (u : J → Batch p) (x : Ω) (v : J → ℝ) :
    ℕ → Batch p → germs (p x) → Prop
  | 0,f,F => Lead (readAt p) s u x v f (evaluate (p x) F)
  | n+1,f,F => Known (readAt p) s f ∧ evaluate (p x) F = 0 ∧
    ∀ i, Sense s u x v n (d i f) (Line.grad F i)

lemma Sense.low (h : Sense s u x v (n+1) f F) : Known (readAt p) s f := h.1

lemma Sense.ev (h : Sense s u x v (n+1) f F) : evaluate (p x) F = 0 := h.2.1

lemma Sense.grad (h : Sense s u x v (n+1) f F) (i : Fin 3) :
    Sense s u x v n (d i f) (Line.grad F i) := h.2.2 i

lemma Sense.down (h : Sense s u x v (n+1) f F) : Sense s u x v n f F := by
  induction n generalizing f F with
  | zero =>
    rw [Sense,h.ev]
    exact h.low.lead
  | succ n ih => exact ⟨h.low,h.ev,fun i => ih (h.grad i)⟩

lemma Sense.base (h : Sense s u x v n f F) (hv : Probe (readAt p) s u x v)
    (hf : Jet s n f) : F ∈ vanish (p x) n := by
  rw [←Recovery.jet_point]
  induction n generalizing f F with
  | zero => exact hv.kill hf.base h
  | succ n ih =>
    exact Recovery.raise (ih h.down hf.down) fun i => ih (h.grad i) (hf.lower i)

lemma Sense.zero : Sense s u x v n 0 0 := by
  induction n with
  | zero => rw [Sense,map_zero];exact Known.zero.lead
  | succ n ih =>
    exact ⟨Known.zero,map_zero _,fun i => by rw [d_zero,Line.grad,Line.diff_zero];exact ih⟩

lemma Sense.add (h : Sense s u x v n f F) (k : Sense s u x v n g G) :
    Sense s u x v n (f+g) (F+G) := by
  induction n generalizing f g F G with
  | zero =>
    rw [Sense,map_add]
    exact Lead.add h k
  | succ n ih =>
    exact ⟨h.low.add k.low,by rw [map_add,h.ev,k.ev,add_zero],fun i => by
      rw [d_add,Umbilic.grad_add,Pi.add_apply]
      exact ih (h.grad i) (k.grad i)⟩

lemma Sense.sub (h : Sense s u x v n f F) (k : Sense s u x v n g G) :
    Sense s u x v n (f-g) (F-G) := by
  induction n generalizing f g F G with
  | zero =>
    rw [Sense,map_sub]
    exact Lead.sub h k
  | succ n ih =>
    exact ⟨h.low.sub k.low,by rw [map_sub,h.ev,k.ev,sub_zero],fun i => by
      rw [d_sub,Line.grad_sub,Pi.sub_apply]
      exact ih (h.grad i) (k.grad i)⟩

end Ray

end Heat.Helmholtz.Rational
