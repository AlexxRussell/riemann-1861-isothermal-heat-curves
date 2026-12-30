module

public import Heat.Helmholtz.JetContraction

@[expose] public section

/-! The principal equation at one persistent root gives both conjugate power constraints. -/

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

lemma Double.powers (ha : Double A z) (hb : Double B w) (he : read p w = read p z)
    (h : Matched (compare A B) (n+4) (n+6)) :
    let L := form (n+5) (compare A B).f
    Kills L (2*(n+5)) 4 ((axisFactor (read p z))^4) ∧
    Kills L (2*(n+5)) 4 ((opposite (read p z))^4) := by
  have hv := ha.high hb he h
  have hu := (base (sound h.1 (h.harmonic (compare_model A B) (by omega)))).next
  constructor
  · intro T ht
    have hh := hu.killC hv T (by omega)
    rw [key_grow,ell_key,neg_mul_neg,←pow_add] at hh
    exact hh
  intro T ht
  have hh := hu.killStar hv T (by omega)
  rw [key_grow_star,star_key,←pow_add] at hh
  exact hh

lemma Simple.powers (ha : Simple A z) (hb : Simple B w) (he : read p w = read p z)
    (h : Matched (compare A B) (n+4) (n+6)) :
    let L := form (n+5) (compare A B).f
    Kills L (2*(n+5)) 6 ((axisFactor (read p z))^6) ∧
    Kills L (2*(n+5)) 6 ((opposite (read p z))^6) := by
  have hv := ha.high hb he h
  have hu := (base (sound h.1 (h.harmonic (compare_model A B) (by omega)))).next.next
  constructor
  · intro T ht
    have hh := hu.killC hv T (by omega)
    rw [key_grow,key_grow,ell_key,neg_mul_neg,←pow_add,neg_mul,←pow_add,mul_neg,map_neg,
      neg_eq_zero] at hh
    exact hh
  intro T ht
  have hh := hu.killStar hv T (by omega)
  rw [key_grow_star,key_grow_star,star_key,←pow_add,←pow_add] at hh
  exact hh

end Heat.Helmholtz.ScalarJet
