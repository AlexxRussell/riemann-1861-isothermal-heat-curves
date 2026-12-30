module

public import Heat.Helmholtz.InputsFinite

@[expose] public section

/-! Restore finitely many control variables in axial order. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Parametric
open Null (germs)
open Line (evaluate)
open Realize (ringAt Compatible Send Transfer)
open Ray (Univariate)
open Heat.Helmholtz.Rational.Cauchy (First)
variable {Ω : Type*} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

open MvPolynomial (pderiv)
variable {A : Type} [CommRing A] [NeZero n] {b : Fin n → K}
  {P : Poly (Index K n)} {T : Index K n → A} {j : Fin n × ℕ} {u : (Fin n × ℕ) → ℤ}

def serial (j : Fin n × ℕ) : ℕ := j.1.val + n * j.2

def pick (n : ℕ) [NeZero n] (k : ℕ) : Fin n × ℕ :=
  (⟨k % n,Nat.mod_lt k (NeZero.pos n)⟩,k/n)

lemma index_pick (n : ℕ) [NeZero n] (k : ℕ) : serial (pick n k) = k :=
  Nat.mod_add_div _ _

lemma pick_index (j : Fin n × ℕ) : pick n (serial j) = j := by
  apply Prod.ext
  · apply Fin.ext
    change (j.1.val + n*j.2)%n = j.1.val
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.1.isLt]
  change (j.1.val + n*j.2)/n = j.2
  rw [Nat.add_mul_div_left _ _ (NeZero.pos n),Nat.div_eq_of_lt j.1.isLt,zero_add]

lemma serial_le (h : serial j ≤ k) : j.2 < k/n+1 := by
  have he : serial j / n = j.2 := congrArg Prod.snd (pick_index j)
  exact Nat.lt_succ_of_le (he ▸ Nat.div_le_div_right h)

omit [NeZero n] in
def mixed (T : Index K n → A) (w : (Fin n × ℕ) → ℤ) (k : ℕ) : Index K n → A :=
  Sum.elim (fun j => if serial j < k then T (.inl j) else (w j : A)) (T ∘ Sum.inr)

omit [NeZero n] in
lemma mixed_zero (T : Index K n → A) (w : (Fin n × ℕ) → ℤ) :
    mixed T w 0 = Sum.elim (fun j => (w j : A)) (T ∘ Sum.inr) := by
  simp [mixed]

omit [NeZero n] in
lemma limit (P : Poly (Index K n)) : ∃ N, ∀ k ≥ N, ∀ {A : Type} [CommRing A] (T : Index K n → A) w,
    applyAt (mixed T w k) P = applyAt T P := by
  induction P using MvPolynomial.induction_on with
  | C j => exact ⟨0,fun _ _ {_} _ _ _ => by rw [applyAt_C,applyAt_C]⟩
  | add f g hf hg =>
    obtain ⟨i,hi⟩ := hf
    obtain ⟨j,hj⟩ := hg
    exact ⟨max i j,fun k hk {_} _ T w => by
      rw [map_add,map_add,hi _ (le_of_max_le_left hk),hj _ (le_of_max_le_right hk)]⟩
  | mul_X f j hf =>
    obtain ⟨i,hi⟩ := hf
    rcases j with j|j
    · refine ⟨max i (serial j+1),fun k hk {_} _ T w => ?_⟩
      rw [map_mul,map_mul,hi _ (le_of_max_le_left hk),applyAt_X,applyAt_X]
      simp only [mixed,Sum.elim_inl,ite_eq_left (show serial j < k from le_of_max_le_right hk)]
    exact ⟨i,fun k hk {_} _ T w => by rw [map_mul,map_mul,hi _ hk,applyAt_X,applyAt_X];rfl⟩

end Parametric

end Heat.Helmholtz.Rational
