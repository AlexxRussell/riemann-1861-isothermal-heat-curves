module

public import Heat.Helmholtz.WavePair

@[expose] public section

/-! Evaluation of the additional fourth-order compatibility rows and their conjugates. -/

noncomputable section
namespace Heat.Helmholtz.Wave
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Heat.Helmholtz.Invertible

open Conic Polynomial
open scoped Polynomial

open Complex
variable {p : Point} {n d : ℕ} {c z : ℂ} {w q : Direction} {P : RingC}
  {G : Fin 3 → germs p} {s : Invertible.Sheet G}


lemma functional_cut (p : Point) (hw : Isotropic w) (q : Direction)
    (hd : P.natDegree ≤ 2*d) :
    functional p w (d+1) (P * cut q) = (q ⬝ᵥ w)*functional p w d P := by
  rw [cut,Finset.mul_sum,map_sum,dotProduct,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm,functional_C,functional_coord p hw i hd,mul_assoc]

lemma functional_four (p : Point) (hw : Isotropic w) (q t : Direction)
    (hd : P.natDegree ≤ 2*d) :
    functional p w (d+4) (P * (cut q ^ 3 * cut t)) =
      ((q ⬝ᵥ w)^3 * (t ⬝ᵥ w))*functional p w d P := by
  have h₁ := deg_mul hd (cut_bound q)
  have h₂ := deg_mul h₁ (cut_bound q)
  have h₃ := deg_mul h₂ (cut_bound q)
  rw [pow_succ,pow_two,←mul_assoc,←mul_assoc,←mul_assoc,
    functional_cut p hw t (d := d+3) (by omega),
    functional_cut p hw q (d := d+2) (by omega),
    functional_cut p hw q (d := d+1) (by omega),
    functional_cut p hw q hd]
  ring

def additional (G : Fin 3 → germs p) (q w : Direction) : Direction :=
  let U := (q ⬝ᵥ w)^3 * (axisC G ⬝ᵥ w)
  ![-J q 1 (G 1)*U,J q 1 (G 0)*U,0]

lemma functional_extra (hw : Isotropic w) (q : Direction)
    (hd : P.natDegree ≤ 2*d) (G : Fin 3 → germs p) (i : Fin 3) :
    functional p w (d+4) ((P • extra G q) i) =
      additional G q w i * functional p w d P := by
  obtain rfl|rfl|rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals simp only [Pi.smul_apply,smul_eq_mul,extra,additional,Matrix.cons_val,
    mul_left_comm P (C _),functional_C,functional_four p hw _ _ hd,mul_zero,map_zero,zero_mul,
    mul_assoc]

end Heat.Helmholtz.Wave
