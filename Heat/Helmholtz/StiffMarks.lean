module

public import Heat.Helmholtz.StiffCritical

@[expose] public section

/-! The chosen root is fixed through the two lower derivative orders for every probe. -/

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


def Marked (D : Bundle p) (z : ComplexBatch p) : Bool → Prop
  | false => ∀ y, ScalarJet.Simple (D.field y) (z y)
  | true => ∀ y, ScalarJet.Double (D.field y) (z y)

def Reads (s : I → Batch p) (z : ComplexBatch p) :=
  Known (readAt p) s (re z) ∧ Known (readAt p) s (im z)

lemma firm_mark {b : Bool} (h : Visible s D k) (hm : Marked D z b) (hz : Reads s z) :
    Firm s u x v 2 z := by
  have hc : Firm s u x v 0 z := ⟨.of_jet hz.1,.of_jet hz.2⟩
  have hp := stable_pol (u:=u) (x:=x) (v:=v) h
  cases b with
  | false =>
    apply Ray.lift_root hc hp
    · exact fun y => (hm y).ordinary
    exact funext fun y => (hm y).root
  | true =>
    apply Ray.lift_root hc hp.derive
    · exact fun y => (hm y).ordinary
    exact funext fun y => (hm y).stationary

lemma mark_jet {b : Bool} (h : Visible s D k) (hm : Marked D z b) (hz : Reads s z) :
    Jet s 1 (re z) ∧ Jet s 1 (im z) := by
  by_cases he : Nonempty Ω
  · obtain ⟨y⟩ := he
    have ht := firm_mark (u:=fun _ : Unit => (0 : Batch p)) (x:=y) (v:=0) h hm hz
    exact ⟨ht.real.same.jet,ht.imag.same.jet⟩
  have hu (f : Batch p) : Jet s 1 f := by
    rw [show f = 0 from funext fun y => (he ⟨y⟩).elim]
    exact Jet.zero
  exact ⟨hu _,hu _⟩

lemma simple_equation (h : Marked D z false) :
    (∑ i, Ray.raiseReal (D.R i) * valueC (cuFam p i) z) = 0 := by
  funext y
  have ht := (h y).shared
  rw [ScalarJet.Field.rad,ScalarJet.eval_contract] at ht
  simp only [Finset.sum_apply,Pi.mul_apply,Ray.raiseReal,D.cubic]
  exact ht

lemma double_equation (h : Marked D z true) (j : Fin 3) :
    (∑ i, Ray.raiseReal (d j (D.P i)) * valueC (sqFam p i) z) = 0 := by
  funext y
  have hh := h y
  have ht := Ray.chain (axis j) (D.field y).pol (z y)
  rw [hh.root,hh.stationary,map_zero,zero_mul,add_zero,ScalarJet.Field.pol,
    constant_contraction,ScalarJet.eval_contract] at ht
  · simp only [Finset.sum_apply,Pi.mul_apply,Ray.raiseReal,d,D.quad]
    exact ht.symm
  intro i
  rw [grow,Derivation.leibniz,ell_static,ell_static,smul_zero,smul_zero,add_zero]

end Stiff

end Heat.Helmholtz.Rational
