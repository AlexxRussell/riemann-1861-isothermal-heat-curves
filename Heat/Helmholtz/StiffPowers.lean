module

public import Heat.Helmholtz.StiffMarks

@[expose] public section

/-! A marked common root kills the two antipodal powers in the null moment functional. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

variable {D : Bundle p} {α : ℝ}

open ScalarJet (coupling weight pivot)
open Line (terms)
variable {A B H V : germs (p x)}

open Ray (Tensor Path Top packet)
open Conic (RingC)
open ScalarJet (P R)
variable {T : Tensor 5}

open Line (expand)
variable {ι : Type*} {U : ι → Batch p} {Y : ι → germs (p x)} {L : germs (p x)}

open ScalarJet (GA lift cvanish ell grow combine act contract)
open Ray (Firm Disc Stable Family valueC formal partialC)
variable {z : ComplexBatch p} {Q : ι → Ray.Family p}

open Heat.Helmholtz.Invertible (cd cd_lift cd_mul pd pd_C pd_X)
variable {M : ι → ComplexBatch p}


open ScalarJet (read axisFactor opposite Kills key_grow key_grow_star ell_key star_key)

lemma simple_high (h : Visible s D k) (hz : Reads s z) (hm : Marked D z false)
    (hv : Probe (readAt p) s u x v) (ha : Sense s u x v 5 D.r A) (ht : Annihilates D x A) :
    ScalarJet.combine (ScalarJet.act (grow (grow (ell (p x)))) (z x))
      (expand (expand (Line.grad A))) ∈ cvanish (p x) 2 := by
  have hf := firm_mark (u:=u) (x:=x) (v:=v) h hm hz
  have hn : evaluate (p x) (8 * D.factor x) ≠ 0 := by
    rw [map_mul,map_ofNat]
    exact mul_ne_zero (by norm_num) (ScalarJet.weight_ne (D.field x))
  rw [show ScalarJet.act (grow (grow (ell (p x)))) (z x) =
    (fun i => valueC (cuFam p i) z x) from rfl]
  exact (eight_response h ha ht.low).force (M:=fun i => valueC (cuFam p i) z) hv hn
    (fun i => (stable_cu i).eval hf) (simple_equation hm)

lemma double_high (h : Visible s D k) (hz : Reads s z) (hm : Marked D z true)
    (hv : Probe (readAt p) s u x v) (ha : Sense s u x v 5 D.r A) (ht : Annihilates D x A) :
    ScalarJet.combine (ScalarJet.act (grow (ell (p x))) (z x))
      (expand (Line.grad A)) ∈ cvanish (p x) 3 := by
  have hf := firm_mark (u:=u) (x:=x) (v:=v) h hm hz
  have hn : evaluate (p x) (4 * D.factor x) ≠ 0 := by
    rw [map_mul,map_ofNat]
    exact mul_ne_zero (by norm_num) (ScalarJet.weight_ne (D.field x))
  rw [show ScalarJet.act (grow (ell (p x))) (z x) =
    (fun i => valueC (sqFam p i) z x) from rfl]
  exact (four_response h ha ht.low).critical (M:=fun i => valueC (sqFam p i) z) hv hn
    (fun i => (stable_sq i).eval hf) (double_equation hm)

lemma simple_powers (h : Visible s D k) (hz : Reads s z) (hm : Marked D z false)
    (hv : Probe (readAt p) s u x v) (ha : Sense s u x v 5 D.r A) (ht : Annihilates D x A) :
    ScalarJet.Kills (Conic.form 5 A) 10 6 ((axisFactor (read (p x) (z x)))^6) ∧
    ScalarJet.Kills (Conic.form 5 A) 10 6 ((ScalarJet.opposite (read (p x) (z x)))^6) := by
  have hh := simple_high h hz hm hv ha ht
  have hu := (ScalarJet.base ht.sound).next.next
  constructor
  · intro T hT
    have he := hu.killC hh T (by omega)
    rw [key_grow,key_grow,ell_key,neg_mul_neg,←pow_add,neg_mul,←pow_add,mul_neg,map_neg,
      neg_eq_zero] at he
    exact he
  intro T hT
  have he := hu.killStar hh T (by omega)
  rw [key_grow_star,key_grow_star,star_key,←pow_add,←pow_add] at he
  exact he

lemma double_powers (h : Visible s D k) (hz : Reads s z) (hm : Marked D z true)
    (hv : Probe (readAt p) s u x v) (ha : Sense s u x v 5 D.r A) (ht : Annihilates D x A) :
    ScalarJet.Kills (Conic.form 5 A) 10 4 ((axisFactor (read (p x) (z x)))^4) ∧
    ScalarJet.Kills (Conic.form 5 A) 10 4 ((ScalarJet.opposite (read (p x) (z x)))^4) := by
  have hh := double_high h hz hm hv ha ht
  have hu := (ScalarJet.base ht.sound).next
  constructor
  · intro T hT
    have he := hu.killC hh T (by omega)
    rw [key_grow,ell_key,neg_mul_neg,←pow_add] at he
    exact he
  intro T hT
  have he := hu.killStar hh T (by omega)
  rw [key_grow_star,star_key,←pow_add] at he
  exact he

end Stiff

end Heat.Helmholtz.Rational
