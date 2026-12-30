module

public import Heat.Helmholtz.JetPolynomial

@[expose] public section

/-! Matching marked roots have the exact contact required to read the extra principal equation. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial

open Cylinder (Spec)
variable {p : Point} {s : Spec} {A B : Field s p} {n : ℕ} {ι : Type*}


variable {z w : GA p}

lemma Simple.contact (ha : Simple A z) (hb : Simple B w) (he : read p w = read p z)
    (h : Matched (compare A B) (n+4) (n+6)) :
    w-z ∈ cvanish p (n+2) := by
  apply implicit A.pol he ha.ordinary
  have hc : B.pol.eval w - A.pol.eval w ∈ cvanish p (n+2) :=
    contract_close _ _ ((quad_change A B).lower h (by omega))
  rw [hb.root,zero_sub] at hc
  rw [ha.root,sub_zero]
  simpa only [neg_neg] using (cvanish p _).neg_mem hc

lemma Double.contact (ha : Double A z) (hb : Double B w) (he : read p w = read p z)
    (h : Matched (compare A B) (n+4) (n+6)) :
    w-z ∈ cvanish p (n+2) := by
  apply implicit A.pol.derivative he ha.ordinary
  have hc : B.pol.derivative.eval w - A.pol.derivative.eval w ∈ cvanish p (n+2) := by
    rw [Field.pol,Field.pol,deriv_contract,deriv_contract]
    exact contract_close _ _ ((quad_change A B).lower h (by omega))
  rw [hb.stationary,zero_sub] at hc
  rw [ha.stationary,sub_zero]
  simpa only [neg_neg] using (cvanish p _).neg_mem hc

lemma Simple.high (ha : Simple A z) (hb : Simple B w) (he : read p w = read p z)
    (h : Matched (compare A B) (n+4) (n+6)) :
    combine (act (grow (grow (ell p))) z)
        (Line.expand (Line.expand (Line.grad (compare A B).f))) ∈ cvanish p (n+2) := by
  apply (cubic_change A B).equation h (by omega) (by simp [weight_ne,map_ofNat])
  have ht := c_eval B.rad (ha.contact hb he h)
  rw [hb.shared,zero_sub] at ht
  change B.rad.eval z - A.rad.eval z ∈ _
  rw [ha.shared,sub_zero]
  simpa only [neg_neg] using (cvanish p _).neg_mem ht

lemma Double.high (ha : Double A z) (hb : Double B w) (he : read p w = read p z)
    (h : Matched (compare A B) (n+4) (n+6)) :
    combine (act (grow (ell p)) z)
        (Line.expand (Line.grad (compare A B).f)) ∈ cvanish p (n+3) := by
  apply (quad_change A B).equation h (by omega) (by simp [weight_ne,map_ofNat])
  have ht := critical B.pol (z := w) (by rw [hb.stationary,map_zero])
    (show z-w ∈ cvanish p (n+2) from by
      rw [←neg_sub w z]
      exact (cvanish p _).neg_mem (ha.contact hb he h))
  rw [hb.root,sub_zero] at ht
  change B.pol.eval z - A.pol.eval z ∈ _
  rw [ha.root,sub_zero]
  exact ht

end Heat.Helmholtz.ScalarJet
