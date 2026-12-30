module

public import Heat.Helmholtz.ConicSite

@[expose] public section

/-! Two Lagrange coordinates suffice in the presence of a simple pair. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


open Submodule.IsPrincipal

variable {S : Set Row} {d n : ℕ} {L : Dual} {R : ℕ → Row}
  {z w : ℂ} {i j : Fin 3} {P : RingC}

def cutoff (z w : ℂ) : RingC := C (z-w)⁻¹ * (Polynomial.X - C w)

lemma cutoff_degree (z w : ℂ) : (cutoff z w).natDegree ≤ 1 := by
  apply natDegree_mul_le.trans
  rw [natDegree_C,zero_add]
  exact (natDegree_sub_le _ _).trans (by simp)

lemma eval_cutoff (h : z ≠ w) : (cutoff z w).eval z = 1 := by
  simp [cutoff,sub_ne_zero.mpr h]

lemma eval_other (z w : ℂ) : (cutoff z w).eval w = 0 := by simp [cutoff]

lemma Pair.contains (h : Pair S z w i j) (I : Ideal RingC) (hi : minors S ⊆ I) :
    divisor z w ∈ I :=
  (mem_iff_generator_dvd I).mpr (divisor_dvd (h.first.generator I hi) (h.second.generator I hi)
    fun y hy hz => regular_generator I hi (h.remaining y hy hz))

lemma both_dvd (h : z ≠ w) (hz : P.eval z = 0) (hw : P.eval w = 0) : divisor z w ∣ P := by
  obtain ⟨Q,hQ⟩ := (dvd_iff_isRoot.mpr hz : Polynomial.X - C z ∣ P)
  rw [hQ,eval_mul,eval_sub,eval_X,eval_C] at hw
  have hm := (mul_eq_zero.mp hw).resolve_left (sub_ne_zero.mpr h.symm)
  rw [hQ,divisor]
  exact mul_dvd_mul (dvd_refl _) (dvd_iff_isRoot.mpr hm)

lemma Pair.kills_vanishing (h : Pair S z w i j) (hr : Table R) (hd : 13 ≤ d)
    (hs : Short S) (hl : Reads S L) (ht : Tests d R L)
    (W : Row) (hb : Bounded (2*d) W)
    (hz : ∀ k, (W k).eval z = 0) (hw : ∀ k, (W k).eval w = 0) : L W = 0 := by
  choose Q hQ using fun k => both_dvd h.distinct (hz k) (hw k)
  have hm := h.contains (reductionIdeal d R L Q) (fun _ hh => family_minor hr hd hs hl hh Q)
  have hu : Reduced d R L (((1 : RingC) * divisor z w) • Q) := hm 1
  rw [one_mul,show divisor z w • Q = W from funext fun k => (hQ k).symm] at hu
  exact hu.vanish hr (by omega) ht hb

def sample (z w : ℂ) (i : Fin 3) := cutoff z w • unit i

theorem Pair.kills (h : Pair S z w i j) (hr : Table R) (hd : 13 ≤ d)
    (hs : Short S) (hl : Reads S L) (ht : Tests d R L)
    (hz : L (sample z w i) = 0) (hw : L (sample w z j) = 0) : Kills d L := by
  intro W hb
  obtain ⟨U,hu,hu',hu₀⟩ := h.first.represent hs hl ((cutoff_degree _ _).trans (by omega)) hz W
  obtain ⟨V,hv,hv',hv₀⟩ := h.second.represent hs hl ((cutoff_degree _ _).trans (by omega)) hw W
  have h₀ := (hu.smul (cutoff_degree z w)).add (hv.smul (cutoff_degree w z))
  have hm := hb.sub (fun k => (h₀ k).trans (by omega))
  have he := h.kills_vanishing hr hd hs hl ht _ hm (by
    intro k
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,eval_sub,eval_add,eval_mul,
      eval_cutoff h.distinct,eval_other,zero_mul,one_mul,hu₀,add_zero,sub_self]) (by
    intro k
    simp only [Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,eval_sub,eval_add,eval_mul,
      eval_cutoff h.distinct.symm,eval_other,zero_mul,one_mul,hv₀,zero_add,sub_self])
  rwa [map_sub,map_add,hu',hv',add_zero,sub_zero] at he

end Heat.Helmholtz.Conic
