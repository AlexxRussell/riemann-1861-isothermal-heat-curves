module

public import Heat.Helmholtz.WavePhase

@[expose] public section

/-! Contraction of homogeneous model jets with all seven symbol rows. -/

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


def functional (p : Point) (w : Direction) (n : ℕ) : RingC →ₗ[ℂ] ℂ :=
  form n (model p w n 1) - I • form n (model p w n I)

lemma functional_C (p : Point) (w : Direction) (n : ℕ) (c : ℂ) (P : RingC) :
    functional p w n (C c * P) = c * functional p w n P := by
  rw [←smul_eq_C_mul,map_smul,smul_eq_mul]

lemma functional_coord (p : Point) (hw : Isotropic w) (j : Fin 3)
    (hd : P.natDegree ≤ 2*n) :
    functional p w (n+1) (P * coord j) = w j * functional p w n P :=
  phase_coord p hw j hd

universe u

lemma functional_bump {ι : Type u} (hw : Isotropic w) (hd : P.natDegree ≤ 2*d)
    (k : ℕ) (A : ι → germs p) (i : ι) :
    functional p w (d+k) (P * bump k A i) = J w k (A i) * functional p w d P := by
  induction k generalizing ι with
  | zero => rw [bump,J,mul_comm,add_zero,functional_C]
  | succ k ih =>
    rw [bump,lowerRow,Finset.mul_sum,map_sum,J,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    have hn := deg_mul hd (bump_degree (expand A) k (i,j))
    rw [←mul_assoc,Nat.add_succ,functional_coord p hw j (by omega),ih]
    unfold Line.expand
    ring

lemma functional_row (hw : Isotropic w) (hd : P.natDegree ≤ 2*d)
    (k : ℕ) (G : Fin 3 → germs p) (i : Fin 3) :
    functional p w (d+(k+1)) (P * Conic.roots G k i) =
      symbolC w G k i * functional p w d P := by
  rw [Conic.roots,Conic.principal,lowerRow,Finset.mul_sum,map_sum,symbolC,alongC,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  have hn := deg_mul hd (bump_degree (adj G) k (i,j))
  rw [←mul_assoc,Nat.add_succ,functional_coord p hw j (by omega),functional_bump hw hd]
  unfold adj
  ring

end Heat.Helmholtz.Wave
