module

public import Heat.Helmholtz.InverseReduce

@[expose] public section

/-! Simple and multiple selected roots have the same contact estimate after the normal gain. The derivative of the cubic then gives a single uniform leading equation. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

open ScalarJet (c_parts lift_small c_lower c_zero c_divide c_product c_eval implicit critical)
variable {p : Point} {G H : Fin 3 → germs p} {s : Sheet G} {t : Sheet H}
  {f g m l a b : germs p} {n k d : ℕ} {A B : Bin p} {u v w : GA p} {z : ℂ}


lemma root_shift (h : trunc p n B = trunc p n A) (he : read p v = read p u)
    (hu : A.eval u = 0) (hv : B.eval v = 0)
    (hd : (A.map (read p)).derivative.eval (read p u) ≠ 0) :
    v - u ∈ cvanish p n := by
  apply implicit A he
  · rwa [←eval_map_apply,←derivative_map]
  rw [hu,←hv]
  exact tr_reduce h.symm v

lemma Root.contact (hu : Root m l z u) (hv : Root a b z v)
    (hn : (bend m l).map (read p) ≠ 0)
    (h : trunc p n (bend a b) = trunc p n (bend m l)) :
    v - u ∈ cvanish p n := by
  have he := hv.value.trans hu.value.symm
  by_cases h1 : ((bend m l).map (read p)).derivative.eval z = 0
  · have h1' : ((bend a b).map (read p)).derivative.eval z = 0 := by rwa [trunc_read h]
    have hh : trunc p n (bend a b).derivative = trunc p n (bend m l).derivative := by
      rw [tr_deriv,tr_deriv,h]
    by_cases h2 : ((bend m l).map (read p)).derivative.derivative.eval z = 0
    · have h2' : ((bend a b).map (read p)).derivative.derivative.eval z = 0 := by rwa [trunc_read h]
      have h0 : ((bend m l).map (read p)).eval z = 0 := by
        rw [←hu.value,eval_map_apply,hu.base,map_zero]
      apply root_shift _ he (hu.second h1 h2) (hv.second h1' h2')
      · rw [←derivative_map,←derivative_map,hu.value]
        exact last_derivative hn h0 h1 h2
      simp only [tr_deriv,h]
    apply root_shift hh he (hu.first h1) (hv.first h1')
    rwa [←derivative_map,hu.value]
  apply root_shift h he hu.base hv.base
  rwa [hu.value]

def jet (k : ℕ) (a : germs p) (w : GA p) := (column k a).eval w

lemma jet_sub (k : ℕ) (a b : germs p) (w : GA p) :
    jet k (a-b) w = jet k a w - jet k b w := by
  rw [jet,jet,jet,column_sub,eval_sub]

lemma read_jet (w : GA p) (k : ℕ) (m : germs p) :
    read p (jet k m w) = J (direction (some (read p w))) k m := by
  rw [jet,←eval_map_apply,eval_column]
  rfl

lemma Root.high (hu : Root m l z u) (hv : Root a b z v)
    (hn : (bend m l).map (read p) ≠ 0)
    (hm : a-m ∈ vanish p (n+3)) (hl : b-l ∈ vanish p (n+3)) :
    jet 1 m u * jet 3 (b-l) u - jet 1 l u * jet 3 (a-m) u ∈ cvanish p (n+1) := by
  have hc := hu.contact hv hn (bend_eq (n := n+1) hm hl)
  have hδ := c_eval (order a b 1) hc
  rw [hv.next,zero_sub] at hδ
  have ht := (cvanish p (n+1)).sub_mem (neg_mem_iff.mp hδ)
    (show (order m l 1).eval u ∈ cvanish p (n+1) by rw [hu.next]; exact (cvanish _ _).zero_mem)
  have h1 := tr_reduce (col_eq (n := n+1) (k := 1) (down hm)) u
  have h2 := tr_reduce (col_eq (n := n+1) (k := 1) (down hl)) u
  have hh := (cvanish p (n+1)).sub_mem ht
    ((cvanish p (n+1)).sub_mem
      ((cvanish p (n+1)).mul_mem_right (jet 3 b u) h1)
      ((cvanish p (n+1)).mul_mem_right (jet 3 a u) h2))
  convert hh using 1
  simp only [jet,column_sub,order_one,skew,eval_sub,eval_mul]
  ring

end Heat.Helmholtz.Invertible
