module

public import Heat.Helmholtz.ConstantJets

@[expose] public section

/-! Polynomial rank and spectral guards for pairs with constant third mode. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ConstantMode
open Null (germs)
open Line (evaluate)
open Realize (Send Transfer)
variable {Ω I : Type} {p : Ω → Point} {o : Point}
  {s : I → Batch p} {φ : Transfer s o}
  {f g : Batch p} {u v : germs o} {a b : Scalar} {μ ν σ c : ℝ}

variable {H : Source p} {y : Fin 4 → ℝ} {n : ℕ}
  {F G : Fin 3 → Batch p}

def gate (u v : germs o) := Ray.area u v * (Ray.minor u v ⬝ᵥ Ray.minor u v)

def guardAt (f g : Batch p) :=
  (chord f g ⬝ᵥ chord f g) * (normal f g ⬝ᵥ normal f g)

lemma gate_iff (u v : germs o) : evaluate o (gate u v) ≠ 0 ↔ Guard u v := by
  rw [Guard,gate,map_mul,mul_ne_zero_iff]

lemma gate_at (f g : Batch p) (x : Ω) : guardAt f g x = gate (f x) (g x) := by
  have ha (i) : A f g i x = Singular.alongGram (f x) (g x) i :=
    vertical_at f g x (metric_at f g x) i
  have hb (i) : B f g i x = Singular.secondGram (f x) (g x) i :=
    vertical_at f g x ha i
  simp only [guardAt,gate,chord,normal,Ray.area,Singular.direction,Ray.minor,dotProduct,
    Fin.sum_univ_three,cross_apply,Pi.mul_apply,Pi.sub_apply,Pi.add_apply,
    Matrix.cons_val,ha,hb,vector,d]

lemma Source.guard (H : Source p) : Good (readAt p) (guardAt H.left H.right) := by
  intro x
  change evaluate _ (guardAt _ _ x) ≠ 0
  rw [gate_at,gate_iff]
  exact (H.pair x).regular

lemma known_guard (hf : Jet s 3 f) (hg : Jet s 3 g) : Known (readAt p) s (guardAt f g) := by
  have ha (i) := (chord_jet hf hg i).base
  have hb (i) := (normal_jet hf hg i).base
  exact (Known.sum fun i => (ha i).mul (ha i)).mul
    (Known.sum fun i => (hb i).mul (hb i))

lemma send_gate (hf : Send φ f u) (hg : Send φ g v) :
    Send φ (guardAt f g) (gate u v) := by
  have ha := send_vertical hf hg (send_metric hf hg)
  have hb := send_vertical hf hg ha
  have hc := send_cross (F:=vector f) (G:=vector g) hf.grad hg.grad
  have hm := send_cross ha hb
  exact (Send.sum fun i => (hc i).mul (hc i)).mul (Send.sum fun i => (hm i).mul (hm i))

end ConstantMode

end Heat.Helmholtz.Rational
