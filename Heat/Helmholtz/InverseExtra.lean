module

public import Heat.Helmholtz.InverseSame

@[expose] public section

/-! A fixed fourth-order test for each selected null direction. Only the original seven rows and ordinary agreement of two solutions are used. -/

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


variable {q : Direction} {P : RingC}

def extra (G : Fin 3 → germs p) (q : Direction) : Row :=
  let U := cut q ^ 3 * cut (axisC G)
  ![C (-J q 1 (G 1)) * U,C (J q 1 (G 0)) * U,0]

lemma extra_bound (G : Fin 3 → germs p) (q : Direction) : Bounded 8 (extra G q) := by
  have ht : (cut q ^ 3 * cut (axisC G)).natDegree ≤ 8 :=
    deg_mul (cut_pow_bound _ _) (cut_bound _)
  intro i
  fin_cases i
  · simp only [extra]
    exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact ht)
  · simp only [extra]
    exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact ht)
  simp [extra]

lemma pair_extra (d : ℕ) (G H : Fin 3 → germs p) (q : Direction) (P : RingC) :
    pairing d H (P • extra G q) =
      -J q 1 (G 1) * form d (H 0) (P * cut q ^ 3 * cut (axisC G)) +
       J q 1 (G 0) * form d (H 1) (P * cut q ^ 3 * cut (axisC G)) := by
  simp only [pairing_apply,Fin.sum_univ_three,extra,Pi.smul_apply,smul_eq_mul,Matrix.cons_val,
    mul_zero,map_zero,add_zero,mul_left_comm P (C _),form_C,mul_assoc]

lemma Root.signed_row (h : Root s.m s.l z u) (h' : Root t.m t.l z v)
    (hn : (bend s.m s.l).map (read p) ≠ 0)
    (hm : t.m-s.m ∈ vanish p (n+3)) (hl : t.l-s.l ∈ vanish p (n+3))
    (hh : Layer (n+3) (H-G)) (b : Bool) (hp : P.natDegree ≤ 2*n) :
    pairing (n+3+1) (H-G) (P • extra G (sign b (direction (some z)))) = 0 := by
  have hz := cForm_zero (polarity_small b (h.coefficient_small h' hn hm hl hh)) P
  have hs (i) : Sound (n+3+1) ((H-G) i) := sound (hh.van i) (hh.harmonic i)
  obtain ⟨ha,hb⟩ := signed_coefficient s t u b (restrict hm (by omega))
    (restrict hl (by omega)) (fun i => restrict (hh.van i) (by omega))
  rw [coefficient,map_add,map_mul,map_mul,map_add,
    cForm_mul _ (fibre_small_jet (k := 3) (hs 0) _ _ _),
    cForm_mul _ (fibre_small_jet (k := 3) (hs 1) _ _ _),
    fibre_read (k := 3) (hs 0) _ _ _ hp,fibre_read (k := 3) (hs 1) _ _ _ hp,ha,hb,h.value] at hz
  rw [pair_extra]
  apply mul_left_cancel₀ s.invert
  rw [mul_zero]
  unfold axisC
  linear_combination hz

end Heat.Helmholtz.Invertible
