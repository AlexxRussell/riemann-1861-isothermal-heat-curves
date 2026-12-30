module

public import Heat.Flows.FixedTrace
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.RingTheory.Polynomial.UniqueFactorization

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace TimeSpace
open Snapshot Polynomial Thermal

variable {I : Set ℝ} {U V W : Submodule ℝ (I → ℝ)} {P : ℝ[X]} {t : ℝ}

/-- We work with functions on the actual time interval. The extension
outside the interval does not enter any of the derivative identities. -/
def extension (I : Set ℝ) : (I → ℝ) →ₗ[ℝ] (ℝ → ℝ) := by
  classical
  exact
    { toFun := fun f t => if ht : t ∈ I then f ⟨t,ht⟩ else 0
      map_add' := fun f g => funext fun t => by by_cases ht : t ∈ I <;> simp [ht]
      map_smul' := fun c f => funext fun t => by by_cases ht : t ∈ I <;> simp [ht] }

@[simp] lemma inside {f : I → ℝ} (ht : t ∈ I) : extension I f t = f ⟨t,ht⟩ := by
  classical
  simp [extension,ht]

def closed (V : Submodule ℝ (I → ℝ)) : Prop :=
  ∀ f ∈ V, ∃ g ∈ V, ∀ t : I, HasDerivAt (extension I f) (g t) (t : ℝ)

lemma closed.sup (hU : closed U) (hV : closed V) : closed (U ⊔ V) := by
  intro f hf
  obtain ⟨u,hu,v,hv,rfl⟩ := Submodule.mem_sup.mp hf
  obtain ⟨w,hw,hw'⟩ := hU u hu
  obtain ⟨z,hz,hz'⟩ := hV v hv
  refine ⟨w+z,Submodule.mem_sup.mpr ⟨w,hw,z,hz,rfl⟩,?_⟩
  intro t
  rw [map_add]
  exact (hw' t).add (hz' t)

lemma closed_span {S : Set (I → ℝ)}
    (h : ∀ f ∈ S, ∃ g ∈ S, ∀ t : I, HasDerivAt (extension I f) (g t) (t : ℝ)) :
    closed (Submodule.span ℝ S) := by
  intro f hf
  induction hf using Submodule.span_induction with
  | mem f hm =>
    obtain ⟨g,hg,hd⟩ := h f hm
    exact ⟨g,Submodule.subset_span hg,hd⟩
  | zero => exact ⟨0,Submodule.zero_mem _,fun t => by rw [map_zero]; exact hasDerivAt_const _ 0⟩
  | add f g _ _ h₁ h₂ =>
    obtain ⟨w,hw,hw'⟩ := h₁
    obtain ⟨z,hz,hz'⟩ := h₂
    exact ⟨w+z,Submodule.add_mem _ hw hz,fun t => by rw [map_add]; exact (hw' t).add (hz' t)⟩
  | smul c f _ h₁ =>
    obtain ⟨w,hw,hw'⟩ := h₁
    exact ⟨c • w,Submodule.smul_mem _ _ hw,fun t => by
      rw [map_smul]; exact (hw' t).const_smul c⟩

def closed.D (h : closed V) : Module.End ℝ V where
  toFun f := ⟨_,(h _ f.property).choose_spec.1⟩
  map_add' f g := by
    apply Subtype.ext
    funext t
    have hd := ((h _ (f+g).property).choose_spec.2 t)
    apply hd.unique
    rw [Submodule.coe_add,map_add]
    exact ((h _ f.property).choose_spec.2 t).add ((h _ g.property).choose_spec.2 t)
  map_smul' c f := by
    apply Subtype.ext
    funext t
    have hd := (h _ (c • f).property).choose_spec.2 t
    apply hd.unique
    rw [Submodule.coe_smul_of_tower,map_smul]
    exact ((h _ f.property).choose_spec.2 t).const_smul c

lemma closed.derivative (h : closed V) (f : V) (t : I) :
    HasDerivAt (extension I f.val) ((h.D f).val t) (t : ℝ) :=
  (h _ f.property).choose_spec.2 t

end TimeSpace
end Heat.Flows
