module

public import Heat.Helmholtz.InverseMoment

@[expose] public section

/-! Leading complex directional derivatives read the corresponding polynomial products against the harmonic projection. -/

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


variable {P : RingC}

lemma cut_bound (q : Direction) : (cut q).natDegree ≤ 2 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact coord_degree i)

lemma cut_pow_bound (q : Direction) (k : ℕ) : (cut q ^ k).natDegree ≤ 2*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,Nat.mul_succ]
    exact deg_mul ih (cut_bound _)

lemma on_cut (q : Direction) (hf : Sound (d+1) f) (hp : P.natDegree ≤ 2*d) :
    form (d+1) f (P*cut q) = ∑ i, q i * form d (diff (axis i) f) P := by
  rw [cut,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm,form_C,symbol (hf d (by omega)).2 i hp]

lemma jet_small (hf : Sound (n+k) f) (w : GA p) (b : Bool) :
    ∀ j < n, polarity p b (jet k f w) ∈ cvanish p j := by
  intro j hj
  exact polarity_small _ (tr_zero.mp (jet_zero w (hf (j+k) (by omega)).1))

lemma jet_read (hf : Sound (n+k) f) (w : GA p) (b : Bool) (hp : P.natDegree ≤ 2*n) :
    cForm n P (polarity p b (jet k f w)) =
      form (n+k) f (P * cut (sign b (direction (some (read p w)))) ^ k) := by
  induction k generalizing f with
  | zero =>
    simp only [jet,column,eval_C,polarity_lift,cForm_lift,pow_zero,mul_one,Nat.add_zero]
  | succ k ih =>
    rw [jet_next,map_sum,map_sum,pow_succ,←mul_assoc,
      show n+(k+1) = n+k+1 by omega,on_cut (d := n+k) _ hf ((deg_mul hp (cut_pow_bound _ k)).trans (by omega))]
    apply Finset.sum_congr rfl
    intro i _
    have hx : Sound (n+k) (diff (axis i) f) := hf.next (axis i)
    rw [mul_comm,map_mul,cForm_mul _ (jet_small (n := n) hx w b),ih hx,read_ray]

lemma fibre_rep (hf : Sound (n+k+1) f) (w : GA p) (V : Fin 3 → germs p) (b : Bool) :
    tr p n (polarity p b (jet k (fibre V f) w)) =
      tr p n (∑ i, lift p (V i) * polarity p b (jet k (diff (axis i) f) w)) := by
  have he : tr p n (jet k (fibre V f) w) =
      tr p n (∑ i, lift p (V i) * jet k (diff (axis i) f) w) := by
    rw [fibre_jet V w (hf (n+k) (by omega)).1,map_sum]
    simp only [map_mul]
  have hh := polarity_small b (tr_eq.mp he)
  rw [map_sub,map_sum] at hh
  simp only [map_mul,polarity_lift] at hh
  exact tr_eq.mpr hh

lemma fibre_read (hf : Sound (n+k+1) f) (w : GA p) (V : Fin 3 → germs p) (b : Bool)
    (hp : P.natDegree ≤ 2*n) :
    cForm n P (polarity p b (jet k (fibre V f) w)) =
      form (n+k+1) f (P * cut (sign b (direction (some (read p w)))) ^ k * cut (vec V)) := by
  rw [cForm_eq (fibre_rep hf w V b),map_sum,on_cut _ hf
    ((deg_mul hp (cut_pow_bound _ k)).trans (by omega))]
  apply Finset.sum_congr rfl
  intro i _
  have hx := hf.next (axis i)
  rw [cForm_mul _ (jet_small (n := n) hx w b),jet_read hx w b hp,ScalarJet.read_lift]
  rfl

lemma fibre_small_jet (hf : Sound (n+k+1) f) (V : Fin 3 → germs p) (w : GA p) (b : Bool) :
    ∀ j < n, polarity p b (jet k (fibre V f) w) ∈ cvanish p j := by
  intro j hj
  exact polarity_small _ (tr_zero.mp (jet_zero w (fibre_small V (hf (j+k+1) (by omega)).1)))

end Heat.Helmholtz.Invertible
