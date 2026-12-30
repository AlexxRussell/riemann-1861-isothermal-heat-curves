module

public import Heat.Helmholtz.CylinderRebuild

@[expose] public section

/-! The reconstructed functions solve the original triple equations exactly when both scalar laws hold. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


variable {s : Spec} {U B : Set Point} {a b c r : Scalar} {x : Point} {G : ℝ → ℝ}

theorem laws_iff (ho : IsOpen U) (hs : s.Distinct) (h : ∀ x ∈ U, Data s r G x)
    (hr : ∀ x ∈ U, regular r (s.mode G r) x) :
    Triple U (s.left G r) (s.mode G r) (s.right G r) s.μ s.ν s.σ ↔
      ∀ x ∈ U, s.Drift r G x ∧ s.Wave r G x := by
  constructor
  · intro ht x hx
    have he := lap_label ht ho hx
    rw [Spec.unshift] at he
    exact ⟨he,ht.second.2 x hx⟩
  intro he
  exact ⟨hs,
    ⟨fun x hx => (h x hx).left.contDiffAt.contDiffWithinAt,
      fun x hx => (h x hx).lap_left (he x hx).1 (he x hx).2⟩,
    ⟨fun x hx => (h x hx).mode.contDiffAt.contDiffWithinAt,fun x hx => (he x hx).2⟩,
    ⟨fun x hx => (h x hx).right.contDiffAt.contDiffWithinAt,
      fun x hx => (h x hx).lap_right (he x hx).1 (he x hx).2⟩,
    fun x hx => (h x hx).rank (hr x hx)⟩

namespace Region

variable (h : Region s B U a b c G)

include h

lemma recovers (hx : x ∈ U) (ho : s.Ordinary G (shear a b s.k x)) :
    let r := shear a b s.k
    a x = s.left G r x ∧ b x = s.mode G r x ∧ c x = s.right G r x := by
  have he := (Spec.forced ho).mp (h.profile.2 _ hx).2
  dsimp only
  refine ⟨?_,he,?_⟩
  · rw [Spec.left,shear,← he,shear]
    ring
  rw [Spec.right,shear,← he,Function.comp_apply]
  exact (h.profile.2 _ hx).1

lemma laws (hx : x ∈ U) (ho : s.Ordinary G (shear a b s.k x)) :
    let r := shear a b s.k
    Data s r G x ∧ regular r (s.mode G r) x ∧ s.Drift r G x ∧ s.Wave r G x := by
  have hd : Data s (shear a b s.k) G x := ⟨h.hr hx,h.hg hx,ho⟩
  have he : s.mode G (shear a b s.k) =ᶠ[𝓝 x] b := by
    filter_upwards [h.patch.eventually_mem hx,hd.near] with y hy hy'
    exact (h.recovers hy hy'.ordinary).2.1.symm
  have hl := lap_label h.triple h.dom (h.sub hx)
  dsimp only
  refine ⟨hd,?_,?_,?_⟩
  · rw [regular,grad_congr he]
    exact (regular_shear (h.ha hx) (h.hb hx) _).mpr (h.reg _ hx)
  · rw [Spec.Drift,he.eq_of_nhds]
    exact hl
  rw [Spec.Wave,lap_congr he,he.eq_of_nhds]
  exact h.triple.second.2 _ (h.sub hx)

end Region

end Heat.Helmholtz.Cylinder
