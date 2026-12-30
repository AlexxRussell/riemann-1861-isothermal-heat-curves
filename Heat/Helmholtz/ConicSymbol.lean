module

public import Heat.Helmholtz.ConicPoint

@[expose] public section

/-! The cofactor symbols in a complex direction are ordinary directional jets. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


universe u
variable {p : Point} {ι : Type u}

def J (w : Direction) : ℕ → germs p → ℂ
  | 0, f => ev f
  | k+1, f => ∑ j, J w k (diff (axis j) f) * w j

def alongC (w : Direction) (k : ℕ) (V : Fin 3 → germs p) : ℂ :=
  ∑ j, J w k (V j) * w j

def symbolC (w : Direction) (G : Fin 3 → germs p) (k : ℕ) : Direction :=
  fun i => alongC w k (cof G i)

lemma spot_bump (s : Option ℂ) (k : ℕ) (A : ι → germs p) (i : ι) :
    spot s (2*k) (bump k A i) = J (direction s) k (A i) := by
  induction k generalizing ι with
  | zero => rw [bump,J,mul_zero,spot_C]
  | succ k ih =>
    rw [bump,lowerRow,map_sum,J,Nat.mul_succ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [spot_mul s (bump_degree (expand A) k (i,j)) (coord_degree j),ih]
    rfl

lemma spot_roots (s : Option ℂ) (k : ℕ) (G : Fin 3 → germs p) :
    spot s (2*(k+1)) ∘ (Conic.roots G k) = symbolC (direction s) G k := by
  funext i
  rw [Function.comp_apply,Conic.roots,principal,lowerRow,map_sum,symbolC,alongC,Nat.mul_succ]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [spot_mul s (bump_degree (adj G) k (i,j)) (coord_degree j),spot_bump]
  rfl

def detC (w : Direction) (G : Fin 3 → germs p) (i j k : ℕ) : ℂ :=
  volumeC (symbolC w G i) (symbolC w G j) (symbolC w G k)

lemma spot_det (s : Option ℂ) (G : Fin 3 → germs p) (i j k : ℕ) :
    spot s (2*(i+1)+(2*(j+1)+2*(k+1)))
      (minor (Conic.roots G i) (Conic.roots G j) (Conic.roots G k)) =
    detC (direction s) G i j k := by
  have hd (n : ℕ) : Bounded (2*(n+1)) (Conic.roots G n) := principal_degree (adj G) n
  rw [spot_minor s (hd i) (hd j) (hd k),spot_roots,spot_roots,spot_roots,detC]

lemma J_scale (w : Direction) (c : ℂ) (k : ℕ) (f : germs p) :
    J (c • w) k f = c^k * J w k f := by
  induction k generalizing f with
  | zero => rw [J,J,pow_zero,one_mul]
  | succ k ih =>
    rw [J,J,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ih,Pi.smul_apply,smul_eq_mul,pow_succ]
    ring

lemma symbolC_scale (w : Direction) (c : ℂ) (k : ℕ) (G : Fin 3 → germs p) :
    symbolC (c • w) G k = c^(k+1) • symbolC w G k := by
  funext i
  simp only [symbolC,alongC,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [J_scale,pow_succ]
  ring

lemma detC_scale (w : Direction) (c : ℂ) (G : Fin 3 → germs p) (i j k : ℕ) :
    detC (c • w) G i j k = c^(i+1) * c^(j+1) * c^(k+1) * detC w G i j k := by
  simp only [detC,volumeC_formula,symbolC_scale,Pi.smul_apply,smul_eq_mul]
  ring

end Heat.Helmholtz.Conic
