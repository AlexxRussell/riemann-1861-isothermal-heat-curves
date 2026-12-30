module

public import Heat.Helmholtz.RationalDirection

@[expose] public section

/-! Cancel regular divisors at arbitrary spatial order. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {J : Type*} [Fintype J] {u : J → Batch p} {x : Ω} {v : J → ℝ}
  {H K : Fin 3 → Fin 3 → ℝ} {T U : Fin 3 → ℝ} {A B : Cube}

variable {X : Collection p}

lemma Jet.cancel (hf : Jet s n f) (hn : Good (readAt p) f) (hg : Jet s n (f*g)) :
    Jet s n g := by
  induction n generalizing g with
  | zero => exact hf.base.cancel hn hg.base
  | succ n ih =>
    have hg' := ih hf.down hg.down
    refine ⟨hg'.base, fun i => ih hf.down ?_⟩
    have h' := hg.lower i
    rw [d_mul] at h'
    simpa only [add_sub_cancel_left] using h'.sub ((hf.lower i).mul hg')

lemma d_one (p : Ω → Point) (i : Fin 3) : d i (1 : Batch p) = 0 := by
  have h := d_mul i (1 : Batch p) 1
  rw [one_mul,mul_one,one_mul] at h
  exact add_eq_left.mp h.symm

lemma d_two (p : Ω → Point) (i : Fin 3) : d i (2 : Batch p) = 0 := by
  rw [show (2 : Batch p) = 1+1 by ring,d_add,d_one,add_zero]

lemma Jet.two : Jet s n 2 := Jet.fixed Known.two (d_two p) n

lemma good_two (p : Ω → Point) : Good (readAt p) 2 := fun x => by rw [map_ofNat];norm_num

lemma Jet.half (hf : Jet s n (2*f)) : Jet s n f := Jet.two.cancel (good_two _) hf

lemma d_gram (i : Fin 3) (f g : Batch p) :
    d i (gram f g) = gram (d i f) g + gram f (d i g) := by
  simp only [gram,vector,dotProduct,d_sum,d_mul,d_comm i,Finset.sum_add_distrib]

lemma d_square (i : Fin 3) (f : Batch p) : d i (gram f f) = 2*gram f (d i f) := by
  rw [d_gram,gram,gram,dotProduct_comm (vector (d i f)),two_mul]

end Heat.Helmholtz.Rational
