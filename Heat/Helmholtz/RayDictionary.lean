module

public import Heat.Helmholtz.RayAssembly

@[expose] public section

/-! The square grid of a marked state in normalized coordinates. Spatial derivatives remain unscaled. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Realize (Domain Solution Preserves Starts Graph Send Transfer Augment extend)
variable {K : Type} {L : SystemN K} {z : K → Batch p}
  {o : Point} {y : K → ℝ} {t : K → germs o}

variable {D : Source p} {φ : Transfer s o}
  {U : Fin 3 → germs o} {a b c : germs o} {T : Coordinate n → germs o}

def rates (T : Coordinate n → germs o) (i : Fin 3) := T (.inl i)

def modes (T : Coordinate n → germs o) (i : Fin 3) := T (.inr (i,0,0))

def frequency (y : Coordinate n → ℝ) (i : Fin 3) := y (.inl i)

def atCart (a : germs o) (i j k : ℕ) :=
  (Null.diff (axis 0))^[i] ((Null.diff (axis 1))^[j] ((Null.diff (axis 2))^[k] a))

def entries (n : ℕ) (μ : Fin 3 → ℝ) (U : Fin 3 → germs o) : Coordinate n → germs o
  | .inl i => Null.const o (μ i)
  | .inr (a,i,j) => if i.val+j.val ≤ n then atCart (U a) i j 0
    else atCart (U a) (n-i.val) (n-j.val) 1

def Represents (φ : Transfer s o) (D : Source p) (n : ℕ) (T : Coordinate n → germs o) :=
  ∀ j, Send φ (state D n j) (T j)

lemma Represents.mode (h : Represents φ D n T) (i : Fin 3) :
    Send φ (D.modes i) (modes T i) := by
  have hh := h (.inr (i,0,0))
  rw [state,grid,ite_eq_left (show (0 : Fin (n+1)).val + (0 : Fin (n+1)).val ≤ n
    from Nat.zero_le _)] at hh
  exact hh

lemma Represents.rate (h : Represents φ D n T) (i : Fin 3) :
    Send φ (const p (D.rates i)) (rates T i) := h (.inl i)

lemma descend (h : Send φ f a) (i : Fin 3) (n : ℕ) :
    Send φ ((d i)^[n] f) ((Null.diff (axis i))^[n] a) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ih.grad _

lemma descend_cart (h : Send φ f a) (i j k : ℕ) :
    Send φ (cart f i j k) (atCart a i j k) :=
  descend (descend (descend h 2 k) 1 j) 0 i

lemma Represents.entries {y : Coordinate n → ℝ} (h : Represents φ D n T)
    (hm : ∀ j, evaluate o (T j) = y j) :
    Ray.entries n (frequency y) (modes T) = T := by
  funext j
  rcases j with i|⟨a,i,j⟩
  · rw [Ray.entries,frequency,←hm]
    exact (h.rate i).const.symm
  rw [Ray.entries]
  have he := h (.inr (a,i,j))
  rw [state,grid] at he
  split at he <;> rename_i hz
  · rw [ite_eq_left hz]
    exact (descend_cart (h.mode a) _ _ _).eq he rfl
  rw [ite_eq_right hz]
  exact (descend_cart (h.mode a) _ _ _).eq he rfl

end Ray

end Heat.Helmholtz.Rational
