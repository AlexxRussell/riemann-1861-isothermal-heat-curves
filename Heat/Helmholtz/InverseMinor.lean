module

public import Heat.Helmholtz.InverseSextic

@[expose] public section

/-! Triangular minors of the seven cofactor rows at horizontal and ordinary directions. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


variable {x y t : SeqC}

def crossJ (x y : SeqC) (i j : ℕ) := x i * y j - x j * y i

lemma aligned {a b : ℕ} (hn : x 1 ≠ 0 ∨ y 1 ≠ 0) (ha : crossJ x y 1 a = 0)
    (hb : crossJ x y 1 b = 0) : crossJ x y a b = 0 := by
  unfold crossJ at *
  rcases hn with h|h
  · apply mul_left_cancel₀ h
    linear_combination x a * hb - x b * ha
  apply mul_left_cancel₀ h
  linear_combination y a * hb - y b * ha

lemma first_minor (x y t : SeqC) :
    let u := graphRow x y t
    volumeC (u 0) (u 1) (u 2) = (t 0)^3 * crossJ x y 1 2 := by
  simp [volumeC_formula,graphRow,leib,nextC,crossJ]
  ring

lemma second_minor (h : crossJ x y 1 2 = 0) (t : SeqC) :
    let u := graphRow x y t
    volumeC (u 0) (u 1) (u 3) = (t 0)^3 * crossJ x y 1 3 := by
  simp [volumeC_formula,graphRow,leib,nextC,crossJ]
  unfold crossJ at h
  linear_combination 3*(t 0)^2*t 1*h

lemma edge_3 (ht : t 0 = 0) (x y : SeqC) :
    let u := graphRow x y t
    volumeC (u 1) (u 2) (u 3) = 6 * (t 1)^3 * crossJ x y 1 2 := by
  simp [volumeC_formula,graphRow,leib,nextC,crossJ,ht]
  ring

lemma edge_4 (ht : t 0 = 0) (h2 : crossJ x y 1 2 = 0) :
    let u := graphRow x y t
    volumeC (u 1) (u 2) (u 4) = 8 * (t 1)^3 * crossJ x y 1 3 := by
  simp [volumeC_formula,graphRow,leib,nextC,crossJ,ht]
  unfold crossJ at h2
  linear_combination 12*(t 1)^2*t 2*h2

set_option maxHeartbeats 900000 in
lemma edge_5 (ht : t 0 = 0) (h2 : crossJ x y 1 2 = 0)
    (h3 : crossJ x y 1 3 = 0) :
    let u := graphRow x y t
    volumeC (u 1) (u 2) (u 5) = 10 * (t 1)^3 * crossJ x y 1 4 := by
  simp [volumeC_formula,graphRow,leib,nextC,crossJ,ht]
  unfold crossJ at h2 h3
  linear_combination 20*(t 1)^2*t 3*h2 + 20*(t 1)^2*t 2*h3

set_option maxHeartbeats 900000 in
lemma edge_6 (ht : t 0 = 0) (h2 : crossJ x y 1 2 = 0)
    (h3 : crossJ x y 1 3 = 0)
    (h4 : crossJ x y 1 4 = 0) :
    let u := graphRow x y t
    volumeC (u 1) (u 2) (u 6) = 12 * (t 1)^3 * crossJ x y 1 5 := by
  simp [volumeC_formula,graphRow,leib,nextC,crossJ,ht]
  unfold crossJ at h2 h3 h4
  linear_combination 30*(t 1)^2*t 4*h2 + 40*(t 1)^2*t 3*h3 + 30*(t 1)^2*t 2*h4

variable {p : Point} {m l : germs p} {G : Fin 3 → germs p} {w : Direction}

def Fails (G : Fin 3 → germs p) (w : Direction) :=
  ∀ i ≤ 6, ∀ j ≤ 6, ∀ k ≤ 6, detC w G i j k = 0

lemma Fails.graph (h : Fails G w) (hg : Graph G m l) :
    let u := graphRow (jets w m) (jets w l) (vectorJets w (Conic.tangent G))
    ∀ i ≤ 6, ∀ j ≤ 6, ∀ k ≤ 6, volumeC (u i) (u j) (u k) = 0 := by
  intro u i hi j hj k hk
  simpa only [hg.det] using h i hi j hj k hk

lemma Fails.ordinary (h : Fails G w) (hg : Graph G m l)
    (ht : alongC w 0 (Conic.tangent G) ≠ 0) :
    crossJ (jets w m) (jets w l) 1 2 = 0 ∧ crossJ (jets w m) (jets w l) 1 3 = 0 := by
  have h2 := h.graph hg 0 (by decide) 1 (by decide) 2 (by decide)
  have h3 := h.graph hg 0 (by decide) 1 (by decide) 3 (by decide)
  rw [first_minor] at h2
  have hv : vectorJets w (Conic.tangent G) 0 ≠ 0 := ht
  have ha := (mul_eq_zero.mp h2).resolve_left (pow_ne_zero _ hv)
  rw [second_minor ha] at h3
  exact ⟨ha,(mul_eq_zero.mp h3).resolve_left (pow_ne_zero _ hv)⟩

lemma Fails.horizontal (h : Fails G w) (hg : Graph G m l)
    (ht : alongC w 0 (Conic.tangent G) = 0)
    (hn : alongC w 1 (Conic.tangent G) ≠ 0) :
    ∀ j ∈ ({2,3,4,5} : Set ℕ), crossJ (jets w m) (jets w l) 1 j = 0 := by
  have hz : vectorJets w (Conic.tangent G) 0 = 0 := ht
  have hv : vectorJets w (Conic.tangent G) 1 ≠ 0 := hn
  have h3 := h.graph hg 1 (by decide) 2 (by decide) 3 (by decide)
  rw [edge_3 hz] at h3
  have a2 := (mul_eq_zero.mp h3).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hv))
  have h4 := h.graph hg 1 (by decide) 2 (by decide) 4 (by decide)
  rw [edge_4 hz a2] at h4
  have a3 := (mul_eq_zero.mp h4).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hv))
  have h5 := h.graph hg 1 (by decide) 2 (by decide) 5 (by decide)
  rw [edge_5 hz a2 a3] at h5
  have a4 := (mul_eq_zero.mp h5).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hv))
  have h6 := h.graph hg 1 (by decide) 2 (by decide) 6 (by decide)
  rw [edge_6 hz a2 a3 a4] at h6
  have a5 := (mul_eq_zero.mp h6).resolve_left (mul_ne_zero (by norm_num) (pow_ne_zero _ hv))
  intro j hj
  simp only [mem_insert_iff,mem_singleton_iff] at hj
  rcases hj with rfl|rfl|rfl|rfl
  · exact a2
  · exact a3
  · exact a4
  exact a5

end Heat.Helmholtz.Invertible
