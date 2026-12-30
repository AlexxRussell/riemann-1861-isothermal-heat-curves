module

public import Heat.Helmholtz.ConicBudget
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-! The reduction ideal contains every three-row minor. Thus no rank drop kills all residual moments. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


open Submodule.IsPrincipal

variable {d i j k : ℕ} {R : ℕ → Row} {L : Dual} {W : Row}

lemma reduce_row (h : Table R) (hd : 13 ≤ d) (ht : Tests d R L) (hk : k ≤ 6) (P : RingC) :
    Reduced d R L (P • R k) := by
  have hm := natDegree_mod_lt P (show (leading R).natDegree ≠ 0 by rw [h.top]; decide)
  have hb : (P % leading R).natDegree + 2*(k+1) ≤ 2*d := by
    rw [h.top] at hm
    omega
  let U := (P / leading R) • R k
  refine ⟨(P % leading R) • R k,fun r =>
    (deg_mul (le_refl _) (h.bound k hk r)).trans hb,ht k hk _ hb,?_⟩
  have he : P-P % leading R = leading R * (P / leading R) :=
    sub_eq_iff_eq_add.mpr (EuclideanDomain.div_add_mod P (leading R)).symm
  rw [← sub_smul,he,mul_smul]
  exact ⟨_,_,_,cramer (R 0) (R 1) (R 2) U⟩

def reductionIdeal (d : ℕ) (R : ℕ → Row) (L : Dual) (W : Row) : Ideal RingC where
  carrier := {P | ∀ Q : RingC, Reduced d R L ((Q*P) • W)}
  zero_mem' := by
    intro Q
    refine ⟨0,fun _ => by simp,map_zero L,0,0,0,?_⟩
    simp
  add_mem' := by
    intro P T hp ht Q
    rw [mul_add,add_smul]
    exact (hp Q).add (ht Q)
  smul_mem' := by
    intro r P hp Q
    rw [smul_eq_mul,← mul_assoc]
    exact hp _

lemma minor_mem (h : Table R) (hd : 13 ≤ d) (ht : Tests d R L)
    (hi : i ≤ 6) (hj : j ≤ 6) (hk : k ≤ 6) (W : Row) :
    minor (R i) (R j) (R k) ∈ reductionIdeal d R L W := by
  intro Q
  rw [mul_comm,mul_smul,cramer]
  exact ((reduce_row h hd ht hi _).add (reduce_row h hd ht hj _)).add (reduce_row h hd ht hk _)

def Full (R : ℕ → Row) : Prop :=
  ∀ z : ℂ, ∃ i ≤ 6, ∃ j ≤ 6, ∃ k ≤ 6, (minor (R i) (R j) (R k)).eval z ≠ 0

lemma unit_of_full (h : Full R) (I : Ideal RingC)
    (hm : ∀ i ≤ 6, ∀ j ≤ 6, ∀ k ≤ 6, minor (R i) (R j) (R k) ∈ I) :
    (1 : RingC) ∈ I := by
  by_cases hu : IsUnit (generator I)
  · exact (mem_iff_generator_dvd I).mpr hu.dvd
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (generator I) (mt isUnit_iff_degree_eq_zero.mpr hu)
  obtain ⟨i,hi,j,hj,k,hk,he⟩ := h z
  obtain ⟨Q,hQ⟩ := (mem_iff_generator_dvd I).mp (hm i hi j hj k hk)
  exact False.elim (he (by rw [hQ,eval_mul,hz.eq_zero,zero_mul]))

theorem full_kills (h : Table R) (hf : Full R) (hd : 13 ≤ d) (ht : Tests d R L) :
    Kills d L := by
  intro W hw
  have he := unit_of_full hf (reductionIdeal d R L W)
    (fun _ hi _ hj _ hk => minor_mem h hd ht hi hj hk _)
  have h₁ : Reduced d R L (((1:RingC)*1) • W) := he 1
  rw [one_mul,one_smul] at h₁
  exact h₁.vanish h (by omega) ht hw

end Heat.Helmholtz.Conic
