module

public import Heat.Helmholtz.EllipticLift

@[expose] public section

/-! Analytic sections of complexified germs and their stable zero tests. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

open Singular (Ground Coherent Stalk)
open Recovery (Model Rows)

abbrev Section (P : Point → Prop) := ∀ p, P p → Q p
abbrev Vector (P : Point → Prop) := ∀ p, P p → V p

variable {P : Point → Prop} {u v w z : Section P} {A B : Vector P}
  {F : Stalk P} {X : ∀ p, P p → Model p}

structure Local (u : Section P) : Prop where
  re : Coherent (P:=P) fun p h => (u p h).re
  im : Coherent (P:=P) fun p h => (u p h).im

def Bundle (A : Vector P) := ∀ i, Local (P:=P) fun p h => A p h i

def Stable {p : Point} (f : Q p) := f = 0 ∨ ev p f ≠ 0

lemma Local.add (hu : Local u) (hv : Local v) :
    Local (P:=P) fun p h => u p h + v p h := ⟨hu.re.add hv.re,hu.im.add hv.im⟩

lemma Local.sub (hu : Local u) (hv : Local v) :
    Local (P:=P) fun p h => u p h - v p h := ⟨hu.re.sub hv.re,hu.im.sub hv.im⟩

lemma Local.mul (hu : Local u) (hv : Local v) :
    Local (P:=P) fun p h => u p h * v p h := by
  constructor
  · simp only [real_mul]
    exact (hu.re.mul hv.re).sub (hu.im.mul hv.im)
  simp only [imag_mul]
  exact (hu.re.mul hv.im).add (hu.im.mul hv.re)

lemma Local.sq (hu : Local u) : Local (P:=P) fun p h => u p h ^ 2 := by
  simp only [_root_.sq]
  exact hu.mul hu

lemma Local.zero (P : Point → Prop) : Local (P:=P) fun _ _ => 0 :=
  ⟨Coherent.const P 0,Coherent.const P 0⟩

lemma Local.neg (hu : Local u) : Local (P:=P) fun p h => -(u p h) := by
  simpa only [zero_sub] using (Local.zero P).sub hu

lemma Local.ofReal (h : Coherent F) : Local (P:=P) fun p hp => emb p (F p hp) :=
  ⟨h,Coherent.const P 0⟩

lemma Local.two (P : Point → Prop) : Local (P:=P) fun _ _ => 2 := by
  simpa only [map_ofNat] using Local.ofReal (Coherent.const P 2)

lemma Local.grad (hu : Local u) : Bundle (P:=P) fun p h => G (u p h) :=
  fun i => ⟨hu.re.grad i,hu.im.grad i⟩

lemma Local.stable (hu : Local u) : Ground P fun p h => Stable (u p h) := by
  apply (hu.re.stable.and hu.im.stable).imp
  intro p h hh
  by_cases hz : ev p (u p h) = 0
  · have hr := congrArg Complex.re hz
    have hi := congrArg Complex.im hz
    exact Or.inl (eq (hh.1.resolve_right (not_not.mpr hr))
      (hh.2.resolve_right (not_not.mpr hi)))
  exact Or.inr hz

end Heat.Helmholtz.Elliptic
