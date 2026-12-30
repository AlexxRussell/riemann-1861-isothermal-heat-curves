module

public import Heat.Helmholtz.SingularReal

@[expose] public section

/-! Analytic representatives for families of scalar germs on an ordinary patch. -/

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

abbrev Stalk (P : Point → Prop) := ∀ y, P y → germs y
abbrev Bundle (P : Point → Prop) := ∀ y, P y → Vec y

variable {P : Point → Prop} {A B : Stalk P} {U V : Bundle P}

def Coherent (A : Stalk P) := ∀ p, P p → ∃ a : Scalar,
  ∀ᶠ x in 𝓝 p, ∀ h : P x, ∃ ha : AnalyticAt ℝ a x, A x h = Null.atPoint ha

def Compatible (U : Bundle P) := ∀ i, Coherent (P:=P) fun x h => U x h i

lemma Coherent.sub (ha : Coherent A) (hb : Coherent B) :
    Coherent (P:=P) fun x h => A x h-B x h := by
  intro p hp
  obtain ⟨a,ha⟩ := ha p hp
  obtain ⟨b,hb⟩ := hb p hp
  refine ⟨a-b,?_⟩
  filter_upwards [ha,hb] with x h₁ h₂
  intro h
  obtain ⟨h₁,r₁⟩ := h₁ h
  obtain ⟨h₂,r₂⟩ := h₂ h
  exact ⟨h₁.sub h₂,by rw [r₁,r₂]; rfl⟩

lemma Coherent.add (ha : Coherent A) (hb : Coherent B) :
    Coherent (P:=P) fun x h => A x h+B x h := by
  intro p hp
  obtain ⟨a,ha⟩ := ha p hp
  obtain ⟨b,hb⟩ := hb p hp
  refine ⟨a+b,?_⟩
  filter_upwards [ha,hb] with x h₁ h₂
  intro h
  obtain ⟨h₁,r₁⟩ := h₁ h
  obtain ⟨h₂,r₂⟩ := h₂ h
  exact ⟨h₁.add h₂,by rw [r₁,r₂]; rfl⟩

lemma Coherent.mul (ha : Coherent A) (hb : Coherent B) :
    Coherent (P:=P) fun x h => A x h*B x h := by
  intro p hp
  obtain ⟨a,ha⟩ := ha p hp
  obtain ⟨b,hb⟩ := hb p hp
  refine ⟨a*b,?_⟩
  filter_upwards [ha,hb] with x h₁ h₂
  intro h
  obtain ⟨h₁,r₁⟩ := h₁ h
  obtain ⟨h₂,r₂⟩ := h₂ h
  exact ⟨h₁.mul h₂,by rw [r₁,r₂]; rfl⟩

lemma Coherent.grad (ha : Coherent A) :
    Compatible (P:=P) fun x h => Line.grad (A x h) := by
  intro i p hp
  obtain ⟨a,ha⟩ := ha p hp
  refine ⟨Helmholtz.D (Helmholtz.axis i) a,?_⟩
  filter_upwards [ha] with x h₁
  intro h
  obtain ⟨h₁,r₁⟩ := h₁ h
  exact ⟨anaD h₁ _,by rw [r₁]; rfl⟩

lemma Coherent.const (P : Point → Prop) (c : ℝ) :
    Coherent (P:=P) fun x _ => Null.const x c :=
  fun _ _ => ⟨fun _ => c,Eventually.of_forall fun _ _ => ⟨analyticAt_const,rfl⟩⟩

end Heat.Helmholtz.Singular
