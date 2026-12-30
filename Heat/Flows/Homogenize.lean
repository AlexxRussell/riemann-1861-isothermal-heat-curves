module

public import Heat.Flows.LineIdentity

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! Homogenization introduces a fourth, scalar coordinate. The identity
then includes all leading terms even for translated quadrics. -/

namespace Quadratic

variable (A B : Mat) (u v : Point) (r : ℝ)

lemma cross_scaled (p q : Point) (s t : ℝ) :
    (s • p) ⨯₃ (t • q) = (s*t) • (p ⨯₃ q) := by
  rw [map_smul,map_smul,LinearMap.smul_apply,smul_smul,mul_comm t]

lemma dot_scaled (p q : Point) (s t : ℝ) :
    (s • p) ⬝ᵥ (t • q) = s*t * (p ⬝ᵥ q) := by
  simp only [smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

lemma first_scaled : first A B (r • u) (r • v) = r^3 • first A B u v := by
  apply three_coords <;>
    simp only [first,cross_scaled,mulVec_smul,dot_scaled,Pi.smul_apply,smul_eq_mul,
      Matrix.cons_val] <;> ring

lemma second_scaled : second A B (r • u) (r • v) = r^4 • second A B u v := by
  have hx (s t : Point) : (r*r*r) • s + (r*(r*r)) • t = (r*r*r) • (s+t) := by
    rw [← mul_assoc,smul_add]
  apply three_coords <;>
    simp only [second,cross_scaled,mulVec_smul,dot_scaled,hx,Pi.smul_apply,smul_eq_mul,
      Matrix.cons_val] <;> ring

lemma wedge_scaled :
    wedge A B (r • u) (r • v) = r^7 • wedge A B u v := by
  rw [wedge,first_scaled,second_scaled,cross_scaled,← pow_add]
  rfl

lemma wedge_cont (p q : Point) : Continuous (fun t : ℝ => wedge A B (u + t • p) (v + t • q)) := by
  have hu : ContDiff ℝ 0 (fun t : ℝ => u + t • p) := by fun_prop
  have hv : ContDiff ℝ 0 (fun t : ℝ => v + t • q) := by fun_prop
  have h := Vec.smooth_cross hu hv
  have r₁ := Vec.smooth_mul A h
  have r₂ := Vec.smooth_mul B h
  have d := (Vec.smooth_cross r₁ hv).add (Vec.smooth_cross hu r₂)
  have l := Vec.smooth_mul A d
  have m := Vec.smooth_mul B d
  exact (Vec.smooth_cross
    (Vec.smooth_triple (Vec.smooth_dot hu r₁)
      ((Vec.smooth_dot hu r₂).add (Vec.smooth_dot hv r₁)) (Vec.smooth_dot hv r₂))
    (Vec.smooth_triple
      ((Vec.smooth_dot r₁ r₁).add (Vec.smooth_dot hu l))
      (((Vec.smooth_dot r₁ r₂).add (Vec.smooth_dot hu m)).add
        ((Vec.smooth_dot r₂ r₁).add (Vec.smooth_dot hv l)))
      ((Vec.smooth_dot r₂ r₂).add (Vec.smooth_dot hv m)))).continuous


def Law (A B : Mat) (u v : Point) :=
  ∀ (x : Point) (t : ℝ), wedge A B (A *ᵥ x + t • u) (B *ᵥ x + t • v) = 0

theorem Form.law {f g : Form} (h : Test f.value g.value) : Law f.A g.A f.l g.l := by
  intro x t
  let F := fun s : ℝ => wedge f.A g.A (f.A *ᵥ x + s • f.l) (g.A *ᵥ x + s • g.l)
  have he (s : ℝ) (hs : s ≠ 0) : F s = 0 := by
    have hs' (m : Form) : m.A *ᵥ x + s • m.l = s • m.U (s⁻¹ • x) := by
      rw [Form.U,mulVec_smul,smul_add,smul_inv_smul₀ hs]
    unfold F
    rw [hs',hs',wedge_scaled,Form.line_identity h,smul_zero]
  by_cases ht : t = 0
  · subst t
    have hc : Continuous F := wedge_cont _ _ _ _ _ _
    have eq : F =ᶠ[𝓝[≠] (0 : ℝ)] fun _ => 0 :=
      eventually_mem_nhdsWithin.mono fun s hs => he s hs
    exact tendsto_nhds_unique (hc.continuousWithinAt (s := {(0:ℝ)}ᶜ) (x := 0))
      (tendsto_const_nhds.congr' eq.symm)
  exact he _ ht

end Quadratic
end Heat.Flows
