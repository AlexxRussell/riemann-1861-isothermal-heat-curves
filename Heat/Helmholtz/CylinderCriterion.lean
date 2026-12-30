module

public import Heat.Helmholtz.CylinderActive
public import Heat.Helmholtz.ConeClass

@[expose] public section

/-! Rank test and the forced fixed singular normal for the scalar reconstruction. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


variable {s : Spec} {B U : Set Point} {a b c r : Scalar} {G : ℝ → ℝ} {x : Point} {μ ν σ k d : ℝ}

lemma Data.speed_grad (h : Data s r G x) :
    gradient (speedSq r) x =
      (deriv (s.A G) (r x) + deriv (s.B G) (r x) * s.mode G r x) • gradient r x +
      s.B G (r x) • gradient (s.mode G r) x := by
  have ha := Spec.analyticA h.ordinary h.profile
  have hb := Spec.analyticB h.ordinary h.profile
  have hm : DifferentiableAt ℝ (fun y => (s.B G ∘ r) y * s.mode G r y) x :=
    ((hb.comp h.label).mul h.mode).differentiableAt
  rw [grad_congr h.kinetic,Weighted.grad_add (ha.comp h.label).differentiableAt hm,
    Weighted.grad_mul (hb.comp h.label).differentiableAt h.mode.differentiableAt,
    Weighted.grad_scalar h.label.differentiableAt ha.differentiableAt,
    Weighted.grad_scalar h.label.differentiableAt hb.differentiableAt,Function.comp_apply]
  module

theorem Data.speed_regular (h : Data s r G x) (hr : regular r (s.mode G r) x) :
    regular r (speedSq r) x := by
  rw [regular,h.speed_grad,map_add,map_smul,cross_self,smul_zero,zero_add,map_smul]
  exact smul_ne_zero (Spec.B_ne h.ordinary) hr

theorem criterion (ho : IsOpen U) (hc : IsPreconnected U) (hn : U.Nonempty)
    (hs : s.Distinct) (h : ∀ x ∈ U, s.ScalarSystem r G x) :
    let a := s.left G r
    let b := s.mode G r
    let c := s.right G r
    IndependentPairs U a b c ∧
      (∀ x ∈ U, regular r (speedSq r) x) ∧
      (∀ x ∈ U, wedge a b x = wedge a b x 0 • direction s.k) ∧
      (RankCase U a b c 3 ↔ HasNonzero U (wedge a b)) := by
  obtain ⟨hd,ht⟩ := (scalar_iff ho hs).mp h
  have hi := active ho hn hd
  have hv : Varying U (s.left G r) (s.mode G r) (s.right G r) :=
    ⟨Fiber.Cone.varied ho hi.1,Fiber.Cone.varied ho hi.2.1,Fiber.Cone.varied ho hi.2.2⟩
  have hp : s.Profile U (s.left G r) (s.mode G r) (s.right G r) G := by
    unfold Spec.Profile
    rw [Spec.unshift]
    refine ⟨?_,fun x hx => ⟨rfl,(hd x hx).1.energy⟩⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (hd x hx).1.profile
  have he : Region s U U (s.left G r) (s.mode G r) (s.right G r) G :=
    ⟨ht,ho,hc,hv.2.2,active_swap hi.2.2,ho,Subset.rfl,
      fun x hx => (regular_shear (hd x hx).1.label (hd x hx).1.mode (-s.k)).mpr (hd x hx).2,hp⟩
  dsimp only
  refine ⟨hi,fun x hx => (hd x hx).1.speed_regular (hd x hx).2,he.global hn,?_⟩
  simp only [RankCase,hv,hi,true_and]
  exact (rank_tests ht ho hc hv.2.2 hi.1).2.2

end Heat.Helmholtz.Cylinder
