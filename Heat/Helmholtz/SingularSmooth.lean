module

public import Heat.Helmholtz.SingularBundle

@[expose] public section

/-! The two normalized labels and direction coefficients are coherent on their common open locus. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
local notation "D" => Umbilic.transport
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

variable {P : Point → Prop} {A B : Stalk P} {U V : Bundle P}

variable {X : ∀ p, P p → Model p}

structure Smooth (X : ∀ p, P p → Model p) : Prop where
  left : Coherent (P:=P) fun x h => (X x h).a
  right : Coherent (P:=P) fun x h => (X x h).b
  diag : Coherent (P:=P) fun x h => (X x h).U 0 0
  cross : Coherent (P:=P) fun x h => (X x h).V 0 0

open Fiber (NormalizedLine)
open Recovery (chart)

abbrev Locus (a b : Scalar) (C E : Labels → Point) (x : Point) := NormalizedLine a b x C E

lemma smooth (a b : Scalar) (C E : Labels → Point) :
    Smooth (P:=Locus a b C E) (fun _ h => chart h) := by
  constructor
  · exact fun _ _ => ⟨a,Eventually.of_forall fun _ h => ⟨h.submersion.aa,rfl⟩⟩
  · exact fun _ _ => ⟨b,Eventually.of_forall fun _ h => ⟨h.submersion.ab,rfl⟩⟩
  · refine fun _ _ => ⟨fun x => E (pair a b x) 0,Eventually.of_forall fun x h => ?_⟩
    exact ⟨_,Recovery.table_at h.submersion _⟩
  refine fun _ _ => ⟨fun x => E (pair a b x) 1,Eventually.of_forall fun x h => ?_⟩
  exact ⟨_,Recovery.table_at h.submersion _⟩

lemma Smooth.normal (h : Smooth X) :
    Compatible (P:=P) fun x k => Singular.normal (X x k) :=
  h.left.grad.sub (h.right.grad.smul h.cross)

lemma Smooth.field (h : Smooth X) :
    Compatible (P:=P) fun x k => (X x k).field := h.left.grad.cross h.right.grad

lemma Smooth.tangent (h : Smooth X) :
    Compatible (P:=P) fun x k => Singular.tangent (X x k) :=
  (h.right.grad.smul (h.normal.dot h.normal)).sub
    (h.normal.smul (h.normal.dot h.right.grad))

lemma Smooth.det (h : Smooth X) :
    Coherent (P:=P) fun x k => (X x k).U 0 0 - (X x k).V 0 0 ^ 2 := by
  simp only [sq]
  exact h.diag.sub (h.cross.mul h.cross)

def ShapeSmooth (X : ∀ p, P p → Model p) (F : ∀ {p}, Model p → Surface p) :=
  ∀ {U V : Bundle P}, Compatible U → Compatible V →
    Coherent (P:=P) fun x h => F (X x h) (U x h) (V x h)

lemma Smooth.principal (h : Smooth X) : ShapeSmooth X (@Singular.principal) :=
  fun {_ _} hu hv => (h.left.hess hu hv).sub (h.cross.mul (h.right.hess hu hv))

lemma Smooth.corrected (h : Smooth X) : ShapeSmooth X (@Singular.corrected) := by
  intro U V hu hv
  have ht : Coherent (P:=P) fun _ _ => 2 := by
    simpa only [map_ofNat] using Coherent.const P 2
  exact (h.principal hu hv).sub ((ht.mul (hu.walk h.cross)).mul (hv.walk h.right))

variable {p : Point} {F : ∀ {p}, Model p → Surface p}

def diagTest (X : Model p) (f : Surface p) :=
  f (tangent X) (tangent X) - (normal X ⬝ᵥ normal X)*f X.field X.field

def mixedTest (X : Model p) (f : Surface p) :=
  f (tangent X) X.field + f X.field (tangent X)

lemma Smooth.diagTest (h : Smooth X) (hf : ShapeSmooth X (@F)) :
    Coherent (P:=P) fun x k => Singular.diagTest (X x k) (F (X x k)) :=
  (hf h.tangent h.tangent).sub ((h.normal.dot h.normal).mul (hf h.field h.field))

lemma Smooth.mixedTest (h : Smooth X) (hf : ShapeSmooth X (@F)) :
    Coherent (P:=P) fun x k => Singular.mixedTest (X x k) (F (X x k)) :=
  (hf h.tangent h.field).add (hf h.field h.tangent)

end Heat.Helmholtz.Singular
