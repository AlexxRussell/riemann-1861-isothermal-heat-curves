module

public import Heat.Helmholtz.CylinderScalar

@[expose] public section

/-! The scalar chart forces the fixed rank-one Gram normal on every connected component of the original domain. -/

noncomputable section
namespace Heat.Helmholtz.Cylinder
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Fiber.Envelope (shear shear_ana shear_grad Coefficient factor_scalar scalar_profile open_label)


variable {s : Spec} {B U : Set Point} {a b c r : Scalar} {G : ℝ → ℝ} {x : Point} {μ ν σ k d : ℝ}


def direction (k : ℝ) : Point := ![1,2*k,k^2]

lemma speed (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) (k : ℝ) :
    direction k ⬝ᵥ gram a b x = speedSq (shear a b k) x := by
  rw [speedSq,shear_grad ha hb,dotProduct_add,add_dotProduct,add_dotProduct,smul_dotProduct,
    dotProduct_smul,dotProduct_smul,smul_dotProduct,dotProduct_comm (gradient b x) (gradient a x)]
  rw [dot₃]
  change 1 * _ + 2*k * _ + k^2 * _ = _
  simp only [gram,Matrix.cons_val,smul_eq_mul]
  ring

lemma fixed_cross {u v : Point} (hu : direction k ⬝ᵥ u = 0)
    (hv : direction k ⬝ᵥ v = 0) :
    u ⨯₃ v = (u ⨯₃ v) 0 • direction k := by
  have he := cross_cross_eq_smul_sub_smul u v (direction k)
  rw [← cross_anticomm,dotProduct_comm u,dotProduct_comm v,hu,hv,zero_smul,zero_smul,sub_self,
    neg_eq_zero] at he
  obtain ⟨t,ht⟩ := Helmholtz.parallel he
    (fun h => one_ne_zero (α := ℝ) (congrFun h 0))
  rw [ht,Pi.smul_apply,smul_eq_mul,show direction k 0 = 1 from rfl,mul_one]

lemma Region.fixed (h : Region s B U a b c G) (hx : x ∈ U)
    (ho : s.Ordinary G (shear a b s.k x)) :
    wedge a b x = wedge a b x 0 • direction s.k := by
  have he : ∀ y ∈ arc a b U x, direction s.k ⬝ᵥ gram a b y = speedSq (shear a b s.k) x := by
    intro y hy
    obtain ⟨hm,ha,hb⟩ := on_arc hy
    have hh : shear a b s.k y = shear a b s.k x := by simp only [shear,ha,hb]
    have hp : s.Ordinary G (shear a b s.k y) := hh.symm ▸ ho
    rw [speed (h.ha hm) (h.hb hm),(Spec.solves hp).mp (h.profile.2 _ hm).2,
      (Spec.solves ho).mp (h.profile.2 _ hx).2,hh,hb]
  obtain ⟨h₁,h₂,_⟩ := normal_jets h.patch (fun _ hy => h.ha hy) (fun _ hy => h.hb hy) he
    (mem_arc a b hx)
  exact fixed_cross h₁ h₂

theorem Region.global (h : Region s B U a b c G) (hn : U.Nonempty) :
    ∀ y ∈ B, wedge a b y = wedge a b y 0 • direction s.k := by
  obtain ⟨x,hx,ho⟩ := h.dense.witness hn
  have hw : AnalyticOnNhd ℝ (wedge a b) B := fun y hy => anaWedge
    (Reg.eigen_analytic h.dom h.triple.first y hy) (Reg.eigen_analytic h.dom h.triple.second y hy)
  have hv : AnalyticOnNhd ℝ (fun y => wedge a b y 0 • direction s.k) B :=
    fun _ hy => anaSmul (anaCoord (hw _ hy) 0) analyticAt_const
  have he : wedge a b =ᶠ[𝓝 x] fun y => wedge a b y 0 • direction s.k := by
    filter_upwards [h.patch.eventually_mem hx,
      (h.hr hx).continuousAt.eventually (Spec.near ho (h.hg hx))] with y hy ho'
    exact h.fixed hy ho'
  exact fun _ hy => hw.eqOn_of_preconnected_of_eventuallyEq hv h.conn (h.sub hx) he hy

end Heat.Helmholtz.Cylinder
