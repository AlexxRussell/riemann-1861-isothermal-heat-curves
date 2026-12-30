module

public import Heat.Helmholtz.FibrePivot

@[expose] public section

/-! Specialize control derivatives to integer constants in descending order until an identity first changes. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
open Realize (Compatible ringAt)
open Ray (data data_succ readings keep_known)
variable {Ω : Type*} {I J : Type} {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {f g : Batch p} {n m : ℕ} {l : Fin 3}

open Ray (Records Rule Aux Plane Slab auxiliary prolong couple)
open Drive (core control speed Lift)
variable {K : Type} {L : Rule K} {a : K → Batch p} {r : Bool → Batch p}
  {y : K → ℝ} {c : Bool → germs 0} {Y : Aux K → germs 0} {o : Point}

variable {P : Poly (Index K)} {w : Labels → ℤ}

variable {A : Type*} [CommRing A] {T : Index K → A} {j : Labels} {k : ℕ}

def serial (j : Labels) : ℕ := 2 * j.2 + if j.1 then 1 else 0

def pick (k : ℕ) : Labels := (decide (k % 2 = 1),k/2)

lemma index_pick (k : ℕ) : serial (pick k) = k := by
  simp only [serial,pick,decide_eq_true_eq]
  split <;> omega

lemma pick_index (j : Labels) : pick (serial j) = j := by
  rcases j with ⟨(_|_),k⟩ <;> simp [serial,pick]
  omega

lemma serial_le (h : serial j ≤ k) : j.2 < k/2+1 := by
  unfold serial at h
  omega

def mixed (T : Index K → A) (w : Labels → ℤ) (k : ℕ) : Index K → A :=
  Sum.elim (fun j => if serial j < k then T (.inl j) else (w j : A)) (T ∘ Sum.inr)

lemma mixed_zero (T : Index K → A) (w : Labels → ℤ) :
    mixed T w 0 = Sum.elim (fun j => (w j : A)) (T ∘ Sum.inr) := by
  simp [mixed]

lemma limit (P : Poly (Index K)) : ∃ N, ∀ k ≥ N, ∀ {A : Type} [CommRing A] (T : Index K → A) w,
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

end Fibre

end Heat.Helmholtz.Rational
