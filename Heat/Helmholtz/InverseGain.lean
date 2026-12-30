module

public import Heat.Helmholtz.InverseNormal

@[expose] public section

/-! Vanishing of the normal homogeneous form gives one extra order of agreement in the graph relation. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial


variable {p : Point} {G H : Fin 3 → germs p} {s : Sheet G} {n : ℕ}

def projection (s : Sheet G) (H : Fin 3 → germs p) :=
  (-evaluate p s.m) • H 0 + (-evaluate p s.l) • H 1 + H 2

lemma projection_form (s : Sheet G) (H : Fin 3 → germs p) (d : ℕ) (P : RingC) :
    pairing d H (P • normal s) = form d (projection s H) P := by
  simp only [pairing_apply,Fin.sum_univ_three,normal,Pi.smul_apply,smul_eq_mul,Matrix.cons_val,
    projection,form_add,form_smul,mul_comm P (C _),form_C,ev,Complex.real_smul,Complex.ofReal_neg,
    one_mul]

lemma projection_sound (s : Sheet G) (h : Layer n H) :
    Sound (n+1) (projection s H) := by
  apply sound
  · exact (vanish p n).add_mem ((vanish p n).add_mem
      (vanish_smul (h.van 0) _) (vanish_smul (h.van 1) _)) (h.van 2)
  exact ((TraceFree.smul (h.harmonic 0) _).add ((h.harmonic 1).smul _)).add (h.harmonic 2)

lemma Valid.projection_gain (hs : Valid s) (hn : 12 ≤ n) (h : Layer n H)
    (ht : Tests (n+1) (Conic.roots G) (pairing (n+1) H)) :
    projection s H ∈ vanish p (n+1) := by
  have hh := projection_sound s h
  refine (separate (n+1) hh hh ?_).1
  intro P hp
  rw [←projection_form,hs.normal_zero (by omega) ht P hp,mul_zero,zero_add]

lemma scalar_gain (h : Layer n H) (g : germs p) (i : Fin 3) :
    (-evaluate p g) • H i + g * H i ∈ vanish p (n+1) := by
  change const p (-evaluate p g) * H i + g * H i ∈ _
  rw [←add_mul,mul_comm]
  apply product_order (m := n) (n := 0)
  · exact h.van _
  exact zero_jet.mpr (by simp)

lemma Valid.contact (hs : Valid s) (hn : 12 ≤ n) (h : Layer n H)
    (ht : Tests (n+1) (Conic.roots G) (pairing (n+1) H)) :
    H 2 - (s.m * H 0 + s.l * H 1) ∈ vanish p (n+1) := by
  have hh := (vanish p (n+1)).sub_mem (hs.projection_gain hn h ht)
    ((vanish p (n+1)).add_mem (scalar_gain h s.m 0) (scalar_gain h s.l 1))
  convert hh using 1
  unfold projection
  abel

end Heat.Helmholtz.Invertible
