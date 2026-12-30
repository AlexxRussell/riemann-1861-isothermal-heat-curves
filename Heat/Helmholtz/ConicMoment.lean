module

public import Heat.Helmholtz.ConicProlong

@[expose] public section

/-! Moments of homogeneous real jets in a complex null-conic chart. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Complex

variable {p : Point} {d i : ℕ} {f g : germs p}

abbrev dx (f : germs p) := diff (axis 0) f
abbrev dy (f : germs p) := diff (axis 1) f
abbrev dz (f : germs p) := diff (axis 2) f

def moment : ℕ → germs p → ℕ → ℂ
  | 0, f, _ => ev f
  | d+1, f, i =>
    if i ≤ 2*d then moment d (dx f) i - I * moment d (dy f) i
    else if i = 2*d+1 then moment d (dz f) (2*d)
    else -moment d (dx f) (2*d) - I * moment d (dy f) (2*d)

lemma front (f : germs p) (hi : i ≤ 2*d) :
    moment (d+1) f i = moment d (dx f) i - I * moment d (dy f) i := by
  rw [moment,ite_eq_left hi]

lemma penultimate (d : ℕ) (f : germs p) :
    moment (d+1) f (2*d+1) = moment d (dz f) (2*d) := by
  rw [moment,ite_eq_right (by omega),ite_eq_left rfl]

lemma back (d : ℕ) (f : germs p) :
    moment (d+1) f (2*d+2) = -moment d (dx f) (2*d) - I * moment d (dy f) (2*d) := by
  rw [moment,ite_eq_right (by omega),ite_eq_right (by omega)]

lemma moment_add (d : ℕ) (f g : germs p) (i : ℕ) :
    moment d (f+g) i = moment d f i + moment d g i := by
  induction d generalizing f g i with
  | zero => simp [moment,ev]
  | succ d ih =>
    rw [moment,moment,moment]
    simp only [dx,dy,dz,diff_add,ih]
    split
    · ring
    split
    · rfl
    ring

lemma moment_zero (h : f ∈ vanish p d) (i : ℕ) : moment d f i = 0 := by
  induction d generalizing i f with
  | zero => simp [moment,ev,eval_zero h]
  | succ d ih =>
    rw [moment]
    simp [dx,dy,dz,ih (lower h _)]

lemma moment_mul (d : ℕ) (f : germs p) (hg : ∀ k < d, g ∈ vanish p k) (i : ℕ) :
    moment d (f*g) i = ev f * moment d g i := by
  induction d generalizing g i with
  | zero => exact ev_mul f g
  | succ d ih =>
    rw [moment,moment]
    have hh (v : Point) (k : ℕ) (hk : k < d) : diff v g ∈ vanish p k :=
      lower (hg (k+1) (by omega)) v
    have hv := hg d (by omega)
    simp only [dx,dy,dz,diff_mul,moment_add,moment_zero ((vanish p _).mul_mem_left _ hv),
      ih (hh _),zero_add]
    split
    · ring
    split
    · rfl
    ring

end Heat.Helmholtz.Conic
