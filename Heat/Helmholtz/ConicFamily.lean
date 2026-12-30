module

public import Heat.Helmholtz.ConicPeel

@[expose] public section

/-! Extra principal rows of degree at most fourteen can be used with the same jet budget. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


open Submodule.IsPrincipal

variable {S : Set Row} {d : ℕ} {R : ℕ → Row} {L : Dual} {W U V : Row}

def family (R : ℕ → Row) := {W | ∃ k ≤ 6, R k = W}

def Short (S : Set Row) := ∀ W ∈ S, Bounded 14 W

def Reads (S : Set Row) (L : Dual) :=
  ∀ W ∈ S, ∀ P : RingC, P.natDegree ≤ 11 → L (P • W) = 0

def minors (S : Set Row) : Set RingC := {P | ∃ U ∈ S, ∃ V ∈ S, ∃ W ∈ S, minor U V W = P}

lemma Table.short (h : Table R) : Short (family R) := by
  rintro _ ⟨k,hk,rfl⟩ i
  exact (h.bound k hk i).trans (by omega)

lemma Tests.reads (ht : Tests d R L) (hd : 13 ≤ d) : Reads (family R) L := by
  rintro _ ⟨k,hk,rfl⟩ P hp
  exact ht k hk P (by omega)

lemma family_reduce (h : Table R) (hd : 13 ≤ d) (hs : Short S) (ht : Reads S L)
    (hw : W ∈ S) (P : RingC) : Reduced d R L (P • W) := by
  have hm := natDegree_mod_lt P (show (leading R).natDegree ≠ 0 by rw [h.top]; decide)
  rw [h.top] at hm
  let U := (P / leading R) • W
  refine ⟨(P % leading R) • W,fun r =>
    (deg_mul (le_refl _) (hs W hw r)).trans (by omega),ht _ hw _ (by omega),?_⟩
  have he : P-P % leading R = leading R * (P / leading R) :=
    sub_eq_iff_eq_add.mpr (EuclideanDomain.div_add_mod P (leading R)).symm
  rw [← sub_smul,he,mul_smul]
  exact ⟨_,_,_,cramer (R 0) (R 1) (R 2) U⟩

lemma family_minor (h : Table R) (hd : 13 ≤ d) (hs : Short S) (ht : Reads S L)
    {P : RingC} (hm : P ∈ minors S) (W : Row) : P ∈ reductionIdeal d R L W := by
  obtain ⟨A,ha,B,hb,D,hc,rfl⟩ := hm
  intro Q
  rw [mul_comm,mul_smul,cramer]
  exact ((family_reduce h hd hs ht ha _).add (family_reduce h hd hs ht hb _)).add
    (family_reduce h hd hs ht hc _)

def Regular (S : Set Row) (z : ℂ) := ∃ M ∈ minors S, M.eval z ≠ 0

lemma regular_generator (I : Ideal RingC) (hi : minors S ⊆ I)
    {z : ℂ} (h : Regular S z) : (generator I).eval z ≠ 0 := by
  obtain ⟨M,hm,hz⟩ := h
  obtain ⟨Q,hQ⟩ := (mem_iff_generator_dvd I).mp (hi hm)
  rw [hQ,eval_mul] at hz
  exact left_ne_zero_of_mul hz

theorem family_kills (h : Table R) (hd : 13 ≤ d) (hs : Short S) (ht : Reads S L)
    (he : Tests d R L) (hf : ∀ z, Regular S z) : Kills d L := by
  intro W hw
  let I := reductionIdeal d R L W
  have hi : minors S ⊆ I := fun _ hm => family_minor h hd hs ht hm W
  have hu : IsUnit (generator I) := by
    by_contra hn
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (generator I) (mt isUnit_iff_degree_eq_zero.mpr hn)
    exact regular_generator I hi (hf z) hz.eq_zero
  have h₁ : (1:RingC) ∈ I := (mem_iff_generator_dvd I).mpr hu.dvd
  have h₂ : Reduced d R L (((1:RingC)*1) • W) := h₁ 1
  rw [one_mul,one_smul] at h₂
  exact h₂.vanish h (by omega) he hw

end Heat.Helmholtz.Conic
