module

public import Heat.Helmholtz.CylinderCriterion

@[expose] public section

/-! A two-index filtration for differences of scalar systems. Spatial derivatives and profile derivatives have different trace costs. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


structure System (p : Point) where
  f : germs p
  g : germs p
  X : ℕ → germs p
  r : germs p
  H : ℕ → germs p
  μ : ℝ
  η : ℝ
  ν : ℝ
  drift : Line.lap f = const p μ * f + const p η * g
  wave : Line.lap g = const p ν * g
  chain : ∀ j t, diff t (X j) = diff t r * X (j+1) + H j * diff t f

variable {p : Point}

inductive Err (S : System p) : ℕ → ℕ → germs p → Prop where
  | zero {n m} : Err S n m 0
  | f {n m} : Err S n m S.f
  | g {n m} : 1 ≤ n → Err S n m S.g
  | profile {n m j} : j ≤ m → Err S n m (S.X j)
  | add {n m x y} : Err S n m x → Err S n m y → Err S n m (x+y)
  | mul {n m x} (c : germs p) : Err S n m x → Err S n m (c*x)
  | step {n m x} (t : Point) : Err S n m x → Err S (n+1) (m+1) (diff t x)
  | up {n m i j x} : Err S n m x → n ≤ i → m ≤ j → Err S i j x

variable {S : System p} {u v : germs p} {n m k j : ℕ}

namespace Err

lemma neg (h : Err S n m u) : Err S n m (-u) := by simpa using h.mul (-1)

lemma sub (h : Err S n m u) (k : Err S n m v) : Err S n m (u-v) := by
  rw [sub_eq_add_neg]
  exact h.add k.neg

lemma mul_right (h : Err S n m u) (v : germs p) : Err S n m (u*v) := by
  rw [mul_comm]
  exact h.mul v

lemma sum {ι : Type*} [Fintype ι] {F : ι → germs p} (h : ∀ i, Err S n m (F i)) :
    Err S n m (∑ i, F i) := by
  classical
  suffices ∀ s : Finset ι, Err S n m (∑ i ∈ s, F i) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

lemma same (h : Err S n m u) (e : u = v) : Err S n m v := e ▸ h

def ideal (S : System p) (n m : ℕ) : Ideal (germs p) where
  carrier := {u | Err S n m u}
  zero_mem' := Err.zero
  add_mem' := Err.add
  smul_mem' := fun c _ h => Err.mul c h

lemma order {N M : ℕ} (h : Err S n m u)
    (hf : S.f ∈ vanish p N) (hg : ∀ k, k+1 ≤ N → S.g ∈ vanish p k)
    (hx : ∀ j k, k ≤ N → j+k ≤ M → S.X j ∈ vanish p k)
    (hn : n+k ≤ N) (hm : m+k ≤ M) : u ∈ vanish p k := by
  induction h generalizing k with
  | zero => exact (vanish p k).zero_mem
  | f => exact restrict hf (by omega)
  | g h => exact hg k (by omega)
  | profile h => exact hx _ k (by omega) (by omega)
  | add _ _ ih ij => exact (vanish p k).add_mem (ih hn hm) (ij hn hm)
  | mul c _ ih => exact (vanish p k).mul_mem_left c (ih hn hm)
  | step t _ ih => exact lower (ih (k := k+1) (by omega) (by omega)) t
  | up _ he hh ih => exact ih (by omega) (by omega)

end Err

end Heat.Helmholtz.ScalarJet
