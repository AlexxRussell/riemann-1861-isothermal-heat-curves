module

public import Heat.Helmholtz.JetSlope

@[expose] public section

/-! Leading variation of both scalar symbols at a matched pair of regular solutions. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Cylinder (Spec)
variable {p : Point} {s : Spec} {A B : Field s p} {n : ℕ} {ι : Type*}


lemma weight_change (A B : Field s p) :
    Err (compare A B) 0 2 (weight B - weight A) := by
  have hi : B.qinv - A.qinv =
      A.qinv * B.qinv * const p s.η * (B.F 1 - A.F 1) := by
    have ha := A.invert
    have hb := B.invert
    unfold pressure at ha hb
    linear_combination A.qinv * hb - B.qinv * ha
  have ht : Err (compare A B) 0 2 (B.qinv - A.qinv) := by
    rw [hi]
    exact .mul _ (Err.profile (j := 1) (by decide))
  have hx : Err (compare A B) 0 2 (B.F 2 - A.F 2) := Err.profile le_rfl
  apply ((ht.mul (A.F 2)).add (hx.mul B.qinv)).same
  unfold weight
  ring

def Change (A B : Field s p) (n : ℕ) (U V H : ι → germs p) (L : germs p) : Prop :=
  (∀ i, Err (compare A B) n (n+2) (V i - U i - L * H i)) ∧
  (∀ i, Err (compare A B) (n+1) (n+3) (H i))

lemma coupling_change (A B : Field s p) :
    Change A B 0 (coupling A A) (coupling B B) (Line.grad (compare A B).f) (2*weight A) := by
  constructor
  · intro i
    apply ((weight_change A B).mul (2*Line.grad B.r i)).same
    simp only [compare,coupling,Line.grad,diff_sub]
    ring
  intro i
  exact (Err.f (n := 0) (m := 2)).step (axis i)

variable {U V H : ι → germs p} {L : germs p}

lemma Change.diff (h : Change A B n U V H L) (i : ι) :
    Err (compare A B) (n+1) (n+3) (V i - U i) := by
  exact (((h.1 i).up (by omega) (by omega)).add ((h.2 i).mul L)).same (sub_add_cancel _ _)

lemma Change.next (h : Change A B n U V H L) :
    Change A B (n+1) (advance s.η (coupling A A) U) (advance s.η (coupling B B) V)
      (expand H) (2*L) := by
  constructor
  · rintro ⟨i,j⟩
    have ha := (h.1 i).step (axis j)
    have hb := ((coupling_change A B).diff j).up (i := n+1) (j := n+3) (by omega) (by omega)
    rw [diff_sub,diff_sub,diff_mul] at ha
    apply ((((ha.mul 2).add ((h.2 i).mul (2*Null.diff (axis j) L))).add
      ((h.diff i).mul (const p s.η * coupling B B j))).add
        (hb.mul (const p s.η * U i))).same
    simp only [advance,expand]
    ring
  rintro ⟨i,j⟩
  exact (h.2 i).step (axis j)

def Field.quad (A : Field s p) := ScalarJet.quad s.η (coupling A A)
def Field.cubic (A : Field s p) := ScalarJet.cubic s.η (coupling A A)

lemma quad_change (A B : Field s p) :
    Change A B 1 A.quad B.quad (expand (Line.grad (compare A B).f)) (2*(2*weight A)) :=
  (coupling_change A B).next

lemma cubic_change (A B : Field s p) :
    Change A B 2 A.cubic B.cubic (expand (expand (Line.grad (compare A B).f)))
      (2*(2*(2*weight A))) :=
  (quad_change A B).next

end Heat.Helmholtz.ScalarJet
