module

public import Heat.Flows.Move

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


/-! On a convex domain a planar quadratic projection cannot acquire
additional Gram values on another component. Equality at the endpoints
annihilates their difference under the derivative at the midpoint. -/

namespace Quadratic

lemma normal_line {U V q r : Point} (h : U ⨯₃ V ≠ 0) (hq : q ≠ 0)
    (ha : U ⬝ᵥ q = 0) (hb : V ⬝ᵥ q = 0)
    (hc : U ⬝ᵥ r = 0) (hd : V ⬝ᵥ r = 0) : ∃ t : ℝ, r = t • q := by
  let w := U ⨯₃ V
  have hw : w ⬝ᵥ (U ⨯₃ V) ≠ 0 := mt dotProduct_self_eq_zero.mp h
  have he : w ⬝ᵥ q ≠ 0 := fun hh => hq (perpendicular_triple hw ha hb hh)
  refine ⟨(w ⬝ᵥ r)/(w ⬝ᵥ q),sub_eq_zero.mp (perpendicular_triple hw ?_ ?_ ?_)⟩
  · rw [dotProduct_sub,dotProduct_smul,hc,ha,smul_zero,sub_zero]
  · rw [dotProduct_sub,dotProduct_smul,hd,hb,smul_zero,sub_zero]
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ he,sub_self]

namespace Form

variable (f g : Form) {x y z : Point}

lemma midpoint :
    gradient f.value ((1/2:ℝ) • x + (1/2:ℝ) • y) ⬝ᵥ (y-x) = f.value y - f.value x := by
  rw [f.grad]
  simp only [U,value,mulVec_add,mulVec_smul,smul_dotProduct,add_dotProduct,dotProduct_sub,
    smul_eq_mul]
  rw [dotProduct_comm (f.A *ᵥ x) x,dotProduct_comm (f.A *ᵥ y) y,
    dotProduct_comm (f.A *ᵥ y) x,dotProduct_comm (f.A *ᵥ x) y,
    f.symm.dotProduct_mulVec_comm (x := y) (y := x)]
  ring

lemma normal_fixed (hz : f.A *ᵥ z = 0) (hc : f.l ⬝ᵥ z = 0) (x : Point) :
    gradient f.value x ⬝ᵥ z = 0 := by
  rw [f.grad,U,smul_dotProduct,add_dotProduct,dotProduct_comm (f.A *ᵥ x),
    f.symm.dotProduct_mulVec_comm,hz,dotProduct_zero,hc,zero_add,smul_zero]

lemma grad_equal (hz : f.A *ᵥ z = 0) {t : ℝ} (hs : y-x = t • z) :
    gradient f.value y = gradient f.value x := by
  have he : f.A *ᵥ y = f.A *ᵥ x := by
    rw [← sub_eq_zero,← mulVec_sub,hs,mulVec_smul,hz,smul_zero]
  rw [f.grad,f.grad,U,U,he]

theorem no_common (h : Test f.value g.value)
    (hf : f.A *ᵥ z = 0) (hg : g.A *ᵥ z = 0) (ha : f.l ⬝ᵥ z = 0) (hb : g.l ⬝ᵥ z = 0) :
    z = 0 := by
  by_contra hn
  obtain ⟨B,h⟩ := h
  obtain ⟨x,hx,y,hy,hne⟩ := h.varies
  have hm : (1/2:ℝ) • x + (1/2:ℝ) • y ∈ B :=
    h.convex hx hy.1 (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨t,ht⟩ := normal_line (h.submersion _ hm) hn (f.normal_fixed hf ha _)
    (g.normal_fixed hg hb _) ((f.midpoint).trans (sub_eq_zero.mpr hy.2.1))
    ((g.midpoint).trans (sub_eq_zero.mpr hy.2.2))
  apply hne
  rw [gram,gram,f.grad_equal hf ht,g.grad_equal hg ht]

end Form
end Quadratic
end Heat.Flows
