module

public import Heat.Helmholtz.EllipticSigns

@[expose] public section

/-! Stability of all three tests on both characteristic sheets. -/

noncomputable section
namespace Heat.Helmholtz.Elliptic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff ComplexConjugate

open Null (germs diff)
open Line (evaluate)

open Singular (Ground Coherent Stalk)
open Recovery (Model Rows)

variable {P : Point → Prop} {u v w z : Section P} {A B : Vector P}
  {F : Stalk P} {X : ∀ p, P p → Model p}

open Singular (det)
variable {p : Point} {H K : Model p} {ζ : ℂ} {r s : germs p} {M : Recovery.Law}

def Tests (H : Model p) (z : Q p) :=
  Stable (test H z) ∧ Stable (coupling H z) ∧ Stable (torsion H z)

def Ready (H : Model p) :=
  ∀ ζ, Roots.Root H ζ → ζ.im ≠ 0 →
    ∃ z, Branch H z ∧ ev p z = ζ ∧ Tests H z

lemma Full.tests (h : Full X) (hz : Local z) :
    Ground P fun p a => Tests (X p a) (z p a) :=
  (h.test_local hz).stable.and ((h.coupling_local hz).stable.and (h.torsion_local hz).stable)

lemma neg_coherent (h : Coherent F) : Coherent (P:=P) fun x hp => -(F x hp) := by
  simpa only [map_zero,zero_sub] using (Coherent.const P 0).sub h

lemma Full.positive (h : Full X) (hp : ∀ p, ∀ a : P p, 0 < evaluate p (det (X p a))) :
    Ground P fun p a => Ready (X p a) := by
  have hr := coherent_root h.det hp
  have hh : Local (P:=P) fun p a => upper (hp p a) := ⟨neg_coherent h.cross,hr⟩
  have hl : Local (P:=P) fun p a => lower (hp p a) := ⟨neg_coherent h.cross,neg_coherent hr⟩
  apply ((h.tests hh).and (h.tests hl)).imp
  intro p a ht ζ hz hn
  obtain ⟨h₀,h₁|h₂⟩ := signs hz hn
  · exact ⟨_,upper_branch h₀,h₁,ht.1⟩
  exact ⟨_,lower_branch h₀,h₂,ht.2⟩

variable {R : Point → Prop}

lemma restrict (h : Coherent F) (hi : ∀ x, R x → P x) :
    Coherent (P:=R) fun x a => F x (hi x a) := by
  intro x a
  obtain ⟨f,hf⟩ := h x (hi x a)
  exact ⟨f,hf.mono fun y hy b => hy (hi y b)⟩

lemma Local.restrict (hu : Local u) (hi : ∀ x, R x → P x) :
    Local (P:=R) fun x a => u x (hi x a) :=
  ⟨Elliptic.restrict hu.re hi,Elliptic.restrict hu.im hi⟩

lemma Full.restrict (h : Full X) (hi : ∀ x, R x → P x) :
    Full (P:=R) fun x a => X x (hi x a) :=
  ⟨⟨Elliptic.restrict h.left hi,Elliptic.restrict h.right hi,
    Elliptic.restrict h.diag hi,Elliptic.restrict h.cross hi⟩,
    fun i j => (h.c i j).restrict hi,fun i j => (h.d i j).restrict hi,
    fun i j => (h.u i j).restrict hi,fun i j => (h.v i j).restrict hi⟩

end Heat.Helmholtz.Elliptic
