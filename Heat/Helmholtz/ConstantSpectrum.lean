module

public import Heat.Helmholtz.ConstantGate

@[expose] public section

/-! The three frequency gaps can be tested simultaneously. -/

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

def gaps {R : Type} [CommRing R] (m : Fin 4 → R) :=
  (m 0-m 1)*(m 0-m 2)*(m 1-m 2)

def constants (H : Source p) (i : Fin 4) := const p (H.marks i)

lemma gaps_ne (y : Fin 4 → ℝ) : gaps y ≠ 0 ↔ Distinct y := by
  simp only [gaps,mul_ne_zero_iff,sub_ne_zero,Distinct,and_assoc]

lemma gaps_good (H : Source p) : Good (readAt p) (gaps (constants H)) := by
  intro x
  rw [gaps,map_mul,map_mul,map_sub,map_sub,map_sub]
  exact (gaps_ne (fun i => H.marks i x)).mpr (H.pair x).distinct

lemma known_gaps (h : ∀ j, Known (readAt p) s (constants H j)) :
    Known (readAt p) s (gaps (constants H)) :=
  (((h 0).sub (h 1)).mul ((h 0).sub (h 2))).mul ((h 1).sub (h 2))

lemma send_gaps {m : Fin 4 → germs o} (h : ∀ j, Send φ (constants H j) (m j)) :
    Send φ (gaps (constants H)) (gaps m) :=
  (((h 0).sub (h 1)).mul ((h 0).sub (h 2))).mul ((h 1).sub (h 2))

lemma gaps_values {m : Fin 4 → germs o} (h : ∀ j, evaluate o (m j) = y j) :
    evaluate o (gaps m) = gaps y := by
  simp only [gaps,map_mul,map_sub,h]

end ConstantMode

end Heat.Helmholtz.Rational
