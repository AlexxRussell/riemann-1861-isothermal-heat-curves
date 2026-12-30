module

public import Heat.Helmholtz.StiffCoefficient

@[expose] public section

/-! At the highest unknown order the symbol response is a scalar multiple of the expanded profile direction. -/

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

open Ray (Tensor Path Top packet)
open Conic (RingC)
open ScalarJet (P R)
variable {T : Tensor 5}

open Line (expand)
variable {ι : Type*} {U : ι → Batch p} {Y : ι → germs (p x)} {L : germs (p x)}


structure Reaction (s : I → Batch p) (u : J → Batch p) (x : Ω) (v : J → ℝ) (n : ℕ)
    (U : ι → Batch p) (Y : ι → germs (p x)) (L : germs (p x)) : Prop where
  flat : ∀ i, Y i ∈ vanish (p x) n
  response : ∀ i, Sense s u x v (n+1) (U i) (L * Y i)

lemma Reaction.next (h : Reaction s u x v (n+1) U Y L) (hk : Visible s D k) (hn : n+1 ≤ 3) :
    Reaction s u x v n (step D U) (expand Y) (L+L) := by
  refine ⟨fun i => Line.lower (h.flat i.1) (axis i.2),?_⟩
  rintro ⟨i,j⟩
  have hd : Sense s u x v (n+1) (d j (U i)) (L * Line.grad (Y i) j) := by
    apply ((h.response i).grad j).change
    rw [Line.grad,diff_mul,Line.grad,add_sub_cancel_right]
    exact Ideal.mul_mem_left _ _ (h.flat i)
  have ht : Jet s (n+1) (const p D.eta * U i * D.Wind j) :=
    ((Jet.fixed hk.eta (d_const _ _) _).mul (h.response i).jet).mul ((hk.wind j).le hn)
  have he := (hd.add hd).add (Ray.silent ht)
  rw [add_zero,←add_mul] at he
  exact he

lemma label_reaction (h : Visible s D k) (hs : Sense s u x v 5 D.r A)
    (ha : A ∈ vanish (p x) 4) :
    Reaction s u x v 3 D.Wind (Line.grad A) (D.factor x + D.factor x) := by
  refine ⟨fun i => Line.lower ha _,fun i => ?_⟩
  have he := (Ray.silent h.factor).mul ((hs.grad i).add (hs.grad i))
  rw [zero_mul,zero_add,mul_add (D.factor x),←add_mul (D.factor x)] at he
  exact he

lemma four_response (h : Visible s D k) (hs : Sense s u x v 5 D.r A)
    (ha : A ∈ vanish (p x) 4) :
    Reaction s u x v 2 D.P (expand (Line.grad A)) (4 * D.factor x) := by
  rw [show 4 * D.factor x = (D.factor x + D.factor x) + (D.factor x + D.factor x) by ring]
  exact (label_reaction h hs ha).next h (by decide)

lemma eight_response (h : Visible s D k) (hs : Sense s u x v 5 D.r A)
    (ha : A ∈ vanish (p x) 4) :
    Reaction s u x v 1 D.R (expand (expand (Line.grad A))) (8 * D.factor x) := by
  rw [show 8 * D.factor x = 4 * D.factor x + 4 * D.factor x by ring]
  exact (four_response h hs ha).next h (by decide)

end Stiff

end Heat.Helmholtz.Rational
