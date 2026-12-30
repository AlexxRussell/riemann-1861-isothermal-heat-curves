module

public import Heat.Helmholtz.RationalMatrix

@[expose] public section

/-! A family-wide elimination principle for linear leading equations. Polynomial relations have finitely many generators, with no pivot choices varying across marks. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

variable {R : Type*} [CommRing R] {Ω I : Type*}
  {τ : Ω → R →+* ℝ} {s : I → R} {f g h : R}

variable {J : Type*} [Fintype J] {u : J → R} {x : Ω} {v : J → ℝ} {r t : ℝ}

theorem reconstruct [Finite I] (h : ∀ x v, Probe τ s u x v → v = 0) :
    ∀ i, Known τ s (u i) := by
  classical
  obtain ⟨F,hF⟩ : (rows τ s u).FG := IsNoetherian.noetherian _
  let M : Matrix (↥F) J (Poly I) := fun i => i.val
  apply rectangular M
  · intro i
    rw [← hF]
    exact Submodule.subset_span i.property
  intro x v hv
  apply h x v
  intro a ha
  rw [← hF] at ha
  induction ha using Submodule.span_induction with
  | mem a ha => exact congrFun hv ⟨a,ha⟩
  | zero => exact form_zero _ _
  | add a b _ _ ha hb => rw [form_add,ha,hb,zero_add]
  | smul c a _ ha => rw [form_smul,ha,mul_zero]

end Heat.Helmholtz.Rational
