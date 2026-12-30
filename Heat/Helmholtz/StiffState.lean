module

public import Heat.Helmholtz.StiffRigid

@[expose] public section

/-! A finite rational state with one entry per symmetric partial derivative of order at most four. -/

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

open Ray (cart atCart)
variable {D : Bundle p} {z : ComplexBatch p} {b : Bool}


abbrev Coordinate := Σ i : Fin 5, Σ j : Fin (5-i.val), Fin (5-(i.val+j.val))
abbrev Slot := (Fin 3 ⊕ Bool) ⊕ Coordinate ⊕ Fin 7 ⊕ Bool ⊕ Unit

def idx (i j k : ℕ) (h : i+j+k ≤ 4) : Coordinate :=
  ⟨⟨i,by omega⟩,⟨j,by simp;omega⟩,⟨k,by simp;omega⟩⟩

lemma valid (a : Coordinate) : a.1.val + a.2.1.val + a.2.2.val ≤ 4 := by
  rcases a with ⟨i,j,k⟩
  change i.val + j.val + k.val ≤ 4
  omega

abbrev freq (i : Fin 3) : Slot := .inl (.inl i)
abbrev shear (b : Bool) : Slot := .inl (.inr b)
abbrev spatial (a : Coordinate) : Slot := .inr (.inl a)
abbrev height (j : Fin 7) : Slot := .inr (.inr (.inl j))
abbrev mark (b : Bool) : Slot := .inr (.inr (.inr (.inl b)))
abbrev other : Slot := .inr (.inr (.inr (.inr ())))
abbrev root : Slot := spatial (idx 0 0 0 (by decide))

def Bundle.rates (D : Bundle p) : Fin 3 → Ω → ℝ := ![D.mu,D.nu,D.sigma]

def Bundle.kappa (D : Bundle p) (x : Ω) := (D.spec x).k
def Bundle.offset (D : Bundle p) (x : Ω) := (D.spec x).d

def state (D : Bundle p) (z : ComplexBatch p) : Slot → Batch p :=
  Sum.elim (Sum.elim (fun i => const p (D.rates i))
      (fun b => const p (if b then D.offset else D.kappa)))
    (Sum.elim (fun a => cart D.r a.1.val a.2.1.val a.2.2.val)
      (Sum.elim (fun j => D.X j.val)
        (Sum.elim (fun b => if b then im z else re z) (fun _ => D.b))))

lemma card : Fintype.card Slot = 50 := by
  have hc : Fintype.card Coordinate = 35 := by
    rw [Fintype.card_sigma]
    simp [Fintype.card_sigma,Fin.sum_univ_succ]
  simp [Slot,hc]

end Stiff

end Heat.Helmholtz.Rational
