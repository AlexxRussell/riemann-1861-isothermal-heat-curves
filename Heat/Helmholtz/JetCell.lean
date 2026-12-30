module

public import Heat.Helmholtz.JetMarkedStep

@[expose] public section

/-! A finite scalar state includes at most one complex parameter at the seed. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Cylinder (Spec)
variable {p : Point} {s : Spec} {A B : Field s p} {n : ℕ} {ι : Type*}


inductive Cell where
  | ordinary
  | simple (τ : ℂ)
  | double (τ : ℂ)

def Cell.Valid : Cell → Field s p → Prop
  | .ordinary, A => A.Test
  | .simple τ, A => ∃ z, read p z = τ ∧ Simple A z
  | .double τ, A => ∃ z, read p z = τ ∧ Double A z


lemma cell_step {c : Cell} (ha : c.Valid A) (hb : c.Valid B)
    (h : Matched (compare A B) (n+4) (n+6)) :
    Matched (compare A B) (n+5) (n+7) := by
  cases c with
  | ordinary =>
    have hh := coupling_close (n := 2) (A := A) (B := B) (restrict h.1 (by omega))
    exact ScalarJet.step h (compare_model A B) ((ordinary_congr s.η hh).mpr ha)
  | simple t =>
    obtain ⟨z,hz,hs⟩ := ha
    obtain ⟨w,hw,ht⟩ := hb
    exact hs.step ht (hw.trans hz.symm) h
  | double t =>
    obtain ⟨z,hz,hs⟩ := ha
    obtain ⟨w,hw,ht⟩ := hb
    exact hs.step ht (hw.trans hz.symm) h

theorem cell_unique {c : Cell} (h : Matched (compare A B) 4 6) (ha : c.Valid A) (hb : c.Valid B) :
    Fixed A B := by
  have he (n : ℕ) : Matched (compare A B) (n+4) (n+6) := by
    induction n with
    | zero => exact h
    | succ n ih => exact cell_step ha hb ih
  obtain ⟨hf,hg,hx⟩ := ScalarJet.complete (compare_model A B) he
  exact ⟨sub_eq_zero.mp hf,sub_eq_zero.mp hg,fun j => sub_eq_zero.mp (hx j)⟩

variable {I : Cell} {r t a b c d e f : Scalar} {G H : ℝ → ℝ} {U : Set Point}

theorem germ_cell (ha : Solution s r G p) (hb : Solution s t H p)
    (hi : I.Valid ha.field) (hj : I.Valid hb.field) (h : Agree r t G H p) :
    Same s r t G H p := same ha hb (cell_unique (matched ha hb h) hi hj)

theorem global_cell (ho : IsOpen U) (hc : IsPreconnected U) (hp : p ∈ U)
    (h : Triple U a b c s.μ s.ν s.σ) (h' : Triple U d e f s.μ s.ν s.σ)
    (ha : Chart s a b c r G p) (hb : Chart s d e f t H p)
    (hi : I.Valid ha.solution.field) (hj : I.Valid hb.solution.field) (he : Agree r t G H p) :
    EqOn d a U ∧ EqOn e b U ∧ EqOn f c U :=
  propagate ho hc hp h h' ha hb (germ_cell ha.solution hb.solution hi hj he)

end Heat.Helmholtz.ScalarJet
