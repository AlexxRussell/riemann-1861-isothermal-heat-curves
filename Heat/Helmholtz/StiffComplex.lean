module

public import Heat.Helmholtz.StiffRoot

@[expose] public section

/-! Transporting a complex conic contraction through a real leading-order probe. -/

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


structure Variation (s : I → Batch p) (u : J → Batch p) (x : Ω) (v : J → ℝ)
    (n : ℕ) (z : ComplexBatch p) (Z : GA (p x)) : Prop where
  real : Sense s u x v n (re z) Z.re
  imag : Sense s u x v n (im z) Z.im

lemma Variation.scalar (ha : Sense s u x v (n+1) f A) (hz : Firm s u x v (n+1) z) :
    Variation s u x v (n+1) (Ray.raiseReal f * z) (lift (p x) A * z x) := by
  have hr : re (Ray.raiseReal f) = f := rfl
  have hi : im (Ray.raiseReal f) = 0 := rfl
  constructor
  · rw [re_mul,hr,hi,zero_mul,sub_zero,Elliptic.real_mul,ScalarJet.lift_re,ScalarJet.lift_im,
      zero_mul,sub_zero]
    have he := ha.mul hz.real.same
    rw [mul_zero,add_zero] at he
    exact he
  rw [im_mul,hr,hi,zero_mul,add_zero,Elliptic.imag_mul,ScalarJet.lift_re,ScalarJet.lift_im,
    zero_mul,add_zero]
  have he := ha.mul hz.imag.same
  rw [mul_zero,add_zero] at he
  exact he

lemma Variation.sum [Fintype ι] {T : ι → ComplexBatch p} {W : ι → GA (p x)}
    (h : ∀ i, Variation s u x v n (T i) (W i)) :
    Variation s u x v n (∑ i,T i) (∑ i,W i) := by
  classical
  generalize (Finset.univ : Finset ι) = M
  induction M using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty]
    exact ⟨Sense.zero,Sense.zero⟩
  | @insert i M hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact ⟨(h i).real.add ih.real,(h i).imag.add ih.imag⟩

lemma Variation.silent {Z : GA (p x)} (h : Variation s u x v n z Z)
    (hv : Probe (readAt p) s u x v) (he : z = 0) : Z ∈ cvanish (p x) n := by
  subst z
  exact ScalarJet.c_parts.mpr ⟨h.real.base hv Jet.zero,h.imag.base hv Jet.zero⟩

end Stiff

end Heat.Helmholtz.Rational
