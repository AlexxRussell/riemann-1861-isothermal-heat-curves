module

public import Heat.Helmholtz.JetCompare

@[expose] public section

/-! The scalar symbol test is intrinsic to the reference solution through its third spatial jet. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial

variable {p : Point} {S : System p} {u v : germs p} {n m k j : ℕ}

variable {C : Fin 3 → germs p} {D : germs p} {N M : ℕ}


open Cylinder (Spec)
variable {s : Spec} {A B : Field s p} {ι : Type*}

def Close (n : ℕ) (U V : ι → germs p) := ∀ i, U i - V i ∈ vanish p n

lemma advance_close {U V : ι → germs p} {C C' : Fin 3 → germs p}
    (η : ℝ) (h : Close (n+1) U V) (hc : Close n C C') :
    Close n (advance η C U) (advance η C' V) := by
  rintro ⟨i,j⟩
  have ht := lower (h i) (axis j)
  rw [diff_sub] at ht
  have hm := (vanish p n).mul_mem_left (const p η * C j) (down (h i))
  have hm' := (vanish p n).mul_mem_left (const p η * V i) (hc j)
  have he := (vanish p n).add_mem ((vanish p n).mul_mem_left 2 ht)
    ((vanish p n).add_mem hm hm')
  convert he using 1
  simp only [advance,Line.expand]
  ring

lemma symbol_close [Fintype ι] {U V : ι → germs p} (h : Close n U V) (q : ι → RingC) :
    restrictSymbol q U = restrictSymbol q V := by
  apply Finset.sum_congr rfl
  intro i _
  have hi := eval_zero (h i)
  rw [map_sub,sub_eq_zero] at hi
  simp only [ev,hi]

lemma ordinary_congr {C C' : Fin 3 → germs p} (η : ℝ) (hc : Close 2 C C') :
    Ordinary η C ↔ Ordinary η C' := by
  have h₁ : Close 1 (quad η C) (quad η C') := advance_close η hc (fun i => down (hc i))
  have h₂ : Close 0 (cubic η C) (cubic η C') :=
    advance_close η h₁ (fun i => down (down (hc i)))
  rw [Ordinary,Ordinary,P,P,R,R,symbol_close h₁,symbol_close h₂]

lemma coupling_close (h : B.r-A.r ∈ vanish p (n+1)) :
    Close n (coupling A B) (coupling A A) := by
  intro i
  have hd := lower h (axis i)
  rw [diff_sub] at hd
  convert (vanish p n).mul_mem_left (weight A) hd using 1
  simp only [coupling,Line.grad]
  ring

def Field.Test (A : Field s p) := Ordinary s.η (coupling A A)

def Fixed (A B : Field s p) := B.r = A.r ∧ B.b = A.b ∧ ∀ j, B.F j = A.F j

theorem field_unique (h : Matched (compare A B) 4 6) (he : A.Test) : Fixed A B := by
  have hh := (ordinary_congr s.η (coupling_close (A := A) (B := B) (down h.1))).mpr he
  obtain ⟨hf,hg,hx⟩ := ScalarJet.unique h (compare_model A B) hh
  exact ⟨sub_eq_zero.mp hf,sub_eq_zero.mp hg,fun j => sub_eq_zero.mp (hx j)⟩

end Heat.Helmholtz.ScalarJet
