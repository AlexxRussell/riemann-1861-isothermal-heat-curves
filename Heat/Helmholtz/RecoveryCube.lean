module

public import Heat.Helmholtz.RecoveryLevel

@[expose] public section

/-! A spatial third-derivative discrepancy is a symmetric trace-free tensor after taking the leading vertical coefficient. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

variable {p : Point} {I : Ideal (germs p)} {a b c d f g h u v t : germs p}
  {A B V : Vec p} {m n k : ℕ}

abbrev Cube := Fin 3 → Fin 3 → Fin 3 → ℝ

structure Harmonic {𝕜 : Type} [AddCommMonoid 𝕜] (T : Fin 3 → Fin 3 → Fin 3 → 𝕜) : Prop where
  left : ∀ i j k, T i j k = T j i k
  right : ∀ i j k, T i j k = T i k j
  trace : ∀ i, ∑ j, T i j j = 0

def cube (V : Vec p) (n : ℕ) (f : germs p) : Cube := fun i j k =>
  level V n (Line.grad (Line.grad (Line.grad f k) j) i)

structure Start (V : Vec p) (n : ℕ) (f : germs p) : Prop where
  ordinary : f ∈ jet (strand V n) 2
  previous : f ∈ jet (prior V n) 3
  source : Line.lap f ∈ jet (strand V n) 2

lemma grad_sum {ι : Type*} [Fintype ι] (G : ι → germs p) (i : Fin 3) :
    Line.grad (∑ j, G j) i = ∑ j, Line.grad (G j) i :=
  diff_sum _ _

lemma Start.harmonic (h : Start V n f) : Harmonic (cube V n f) := by
  refine ⟨fun i j k => ?_,fun i j k => ?_,fun i => ?_⟩
  · unfold cube Line.grad
    rw [comm (axis i) (axis j)]
  · unfold cube Line.grad
    rw [comm (axis j) (axis k)]
  have ht := level_eq (V:=V) (n:=n) (lower_grad (down h.source) i)
  rw [trace_sum,grad_sum,map_sum] at ht
  exact ht

lemma Start.unique (h : Start V n f) (hz : cube V n f = 0) : f ∈ jet (strand V n) 3 := by
  apply raise h.ordinary
  intro k
  apply raise (lower_grad h.ordinary k)
  intro j
  apply raise (lower_grad (lower_grad h.ordinary k) j)
  intro i
  apply level_mem (lower_grad (lower_grad (lower_grad h.previous k) j) i)
  exact congrFun (congrFun (congrFun hz i) j) k

lemma start_grad (i : Fin 3) (hf : f ∈ strand V n) (hi : Line.grad f i ∈ prior V n)
    (g : germs p) : level V n (Line.grad (g*f) i) =
    evaluate p g * level V n (Line.grad f i) := by
  rw [grad_mul,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    map_add,level_eq ((strand V n).mul_mem_right _ hf),zero_add,level_mul hi]

end Heat.Helmholtz.Recovery
