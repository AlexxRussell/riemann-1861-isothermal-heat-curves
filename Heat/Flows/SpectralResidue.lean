module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith
public import Mathlib.Basic.Real.Basic

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module


abbrev P := Polynomial ℝ
abbrev Vec := Fin 4 → P
abbrev Space := Submodule P Vec

abbrev Residue (d : P) := P ⧸ Ideal.span {d}

variable {a d : P}

def action (d a : P) : Residue d →ₗ[ℝ] Residue d :=
  Algebra.lmul ℝ _ (AdjoinRoot.mk d a)

lemma action_eq (a : P) (x : Residue d) : action d a x = a • x := rfl

lemma finite (hd : d ≠ 0) : FiniteDimensional ℝ (Residue d) :=
  (AdjoinRoot.powerBasis hd).finite

lemma dim (d : P) : finrank ℝ (Residue d) = d.natDegree :=
  finrank_quotient_span_eq_natDegree

def reduce (ha : a ∣ d) : Residue d →ₗ[ℝ] Residue a :=
  (AdjoinRoot.algHomOfDvd ℝ d a ha).toLinearMap

lemma reduce_mk (ha : a ∣ d) (p : P) :
    reduce ha (AdjoinRoot.mk d p) = AdjoinRoot.mk a p := by
  change AdjoinRoot.algHomOfDvd ℝ d a ha (AdjoinRoot.mk d p) = AdjoinRoot.mk a p
  rw [AdjoinRoot.coe_algHomOfDvd]
  exact AdjoinRoot.aeval_eq p

lemma onto (ha : a ∣ d) : Function.Surjective (reduce ha) := by
  intro x
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  exact ⟨_,reduce_mk ha p⟩

lemma image (ha : a ∣ d) : LinearMap.range (action d a) = LinearMap.ker (reduce ha) := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩
    obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective y
    change reduce ha (AdjoinRoot.mk d a * AdjoinRoot.mk d p) = 0
    erw [← map_mul,reduce_mk,AdjoinRoot.mk_eq_zero]
    exact dvd_mul_right _ _
  intro h
  obtain ⟨p,rfl⟩ := AdjoinRoot.mk_surjective x
  erw [LinearMap.mem_ker,reduce_mk,AdjoinRoot.mk_eq_zero] at h
  obtain ⟨q,rfl⟩ := h
  exact ⟨AdjoinRoot.mk d q,(map_mul _ a q).symm⟩

lemma dim_kernel (hd : d ≠ 0) (ha : a ∣ d) :
    finrank ℝ (LinearMap.ker (action d a)) = a.natDegree := by
  let _ := finite hd
  have hl := (action d a).finrank_range_add_finrank_ker
  have hr := (reduce ha).finrank_range_add_finrank_ker
  rw [image ha] at hl
  rw [LinearMap.range_eq_top.mpr (onto ha),finrank_top,dim] at hr
  omega

end Spectral
end Heat.Flows
