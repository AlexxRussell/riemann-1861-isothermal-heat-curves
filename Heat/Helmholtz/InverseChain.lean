module

public import Heat.Helmholtz.InverseMinor

@[expose] public section

/-! Spatial derivatives of the cubic at a loss of rank, with the auxiliary parameter held fixed. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


variable {p : Point} {m l : germs p} {G : Fin 3 → germs p} {z : ℂ}

def skew (m l : germs p) (i j : ℕ) :=
  column i m * column j l - column j m * column i l

def order (m l : germs p) (k : ℕ) := (flow p)^[k] (bend m l)

lemma order_zero (m l : germs p) : order m l 0 = skew m l 1 2 := rfl
lemma order_next (m l : germs p) (k : ℕ) : order m l (k+1) = flow p (order m l k) :=
  Function.iterate_succ_apply' _ _ _

lemma flow_skew (m l : germs p) (i j : ℕ) :
    flow p (skew m l i j) = skew m l (i+1) j + skew m l i (j+1) := by
  simp only [skew,map_sub,flow_mul,flow_column]
  ring

lemma order_one (m l : germs p) : order m l 1 = skew m l 1 3 := by
  rw [order_next,order_zero,flow_skew,show skew m l 2 2 = 0 from sub_self _,zero_add]

lemma order_two (m l : germs p) : order m l 2 = skew m l 2 3 + skew m l 1 4 :=
  by rw [order_next,order_one,flow_skew]

lemma order_three (m l : germs p) : order m l 3 =
    skew m l 2 4 + (skew m l 2 4 + skew m l 1 5) := by
  rw [order_next,order_two,map_add,flow_skew,flow_skew,
    show skew m l 3 3 = 0 from sub_self _,zero_add]

lemma eval_column (z : ℂ) (k : ℕ) (a : germs p) :
    ((column k a).map (read p)).eval z = jets (direction (some z)) a k := by
  simpa only [finite_spot,jets] using column_at (some z) k a

lemma eval_stream (z : ℂ) (k : ℕ) (u : Fin 3 → germs p) :
    ((stream k u).map (read p)).eval z = alongC (direction (some z)) k u := by
  simpa only [finite_spot] using stream_at (some z) k u

lemma eval_skew (z : ℂ) (m l : germs p) (i j : ℕ) :
    ((skew m l i j).map (read p)).eval z =
    crossJ (jets (direction (some z)) m) (jets (direction (some z)) l) i j := by
  simp only [skew,Polynomial.map_sub,Polynomial.map_mul,eval_sub,eval_mul,eval_column,crossJ]

lemma Fails.edge (h : Fails G (direction (some z))) (hg : Graph G m l)
    (ht : alongC (direction (some z)) 0 (Conic.tangent G) = 0)
    (hn : alongC (direction (some z)) 1 (Conic.tangent G) ≠ 0)
    (hu : J (direction (some z)) 1 m ≠ 0 ∨ J (direction (some z)) 1 l ≠ 0) :
    ∀ k ≤ 3, ((order m l k).map (read p)).eval z = 0 := by
  have hh := h.horizontal hg ht hn
  have h2 := hh 2 (by simp)
  have h3 := hh 3 (by simp)
  have h4 := hh 4 (by simp)
  have h5 := hh 5 (by simp)
  have h23 := aligned hu h2 h3
  have h24 := aligned hu h2 h4
  intro k hk
  interval_cases k <;> simp only [order_zero,order_one,order_two,order_three,
    Polynomial.map_add,eval_add,eval_skew,h2,h3,h4,h5,h23,h24,add_zero]

lemma Fails.inner (h : Fails G (direction (some z))) (hg : Graph G m l)
    (ht : alongC (direction (some z)) 0 (Conic.tangent G) ≠ 0) :
    ((bend m l).map (read p)).eval z = 0 ∧
    ((order m l 1).map (read p)).eval z = 0 := by
  change ((skew m l 1 2).map (read p)).eval z = 0 ∧ _
  rw [eval_skew,order_one,eval_skew]
  exact h.ordinary hg ht

end Heat.Helmholtz.Invertible
