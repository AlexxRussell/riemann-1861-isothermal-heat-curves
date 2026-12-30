module

public import Heat.Flows.KernelReduce

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

variable {k b c d e f n u v w : ℝ}

/- Nonzero quadratic term in the kernel coordinate. -/
set_option maxHeartbeats 2400000 in
lemma kernel_leading (h : System k b 0 0 e f 0 0 n u v w)
    (hk : k ≠ 0) (hk' : k ≠ 1) (hf : f ≠ 0) :
    b = 0 ∨ (k = -1 ∧ e = f) := by
  have hv : wedge (M k) (N b 0 0 e f) ![1,0,0] ![0,b,f] = 0 := by
    simpa using h.leading 1 0 1
  have he : b*f^3*k*(k-1)*(k+1) = 0 := by
    rw [← show wedge (M k) (N b 0 0 e f) ![1,0,0] ![0,b,f] 2 =
      b*f^3*k*(k-1)*(k+1) by expand_wedge; ring,hv]
    rfl
  have hj : -b*f^3*k*(e-f)*(k-1) = 0 := by
    rw [← show wedge (M k) (N b 0 0 e f) ![1,0,0] ![0,b,f] 1 =
      -b*f^3*k*(e-f)*(k-1) by expand_wedge; ring,hv]
    rfl
  by_cases hb : b = 0
  · exact Or.inl hb
  simp [mul_eq_zero,hb,hk,hf,sub_ne_zero.mpr hk'] at he hj
  exact Or.inr ⟨by linarith,by linarith⟩

def span_z (k b e f n u v x y t : ℝ) : ℝ :=
  wedge (M k) (N b 0 0 e f) ![x,k*y,n] ![b*y+u,b*x+e*y+v,t] 2

lemma span_zero (h : System k b 0 0 e f 0 0 n u v w) (hf : f ≠ 0) (x y t : ℝ) :
    span_z k b e f n u v x y t = 0 := by
  have hh := h x y ((t-w)/f) 1
  simp only [eqn,mul_zero,zero_mul,one_mul,add_zero,zero_add,mul_div_cancel₀ _ hf,
    sub_add_cancel] at hh
  exact congrFun hh 2

def thirdDifference (g : ℝ → ℝ) := g 2 - 3*g 1 + 3*g 0 - g (-1)

set_option maxHeartbeats 5000000 in
lemma third_x (k b e f n u v : ℝ) :
    thirdDifference (span_z k b e f n u v 1 0) = 6*k*(k-1)*(b*(k+1)+k*v) := by
  unfold thirdDifference span_z
  expand_wedge
  ring


set_option maxHeartbeats 5000000 in
lemma third_y (k b e f n u v : ℝ) :
    thirdDifference (span_z k b e f n u v 0 1) = 6*k^3*(k-1)*(b*(k+1)+u) := by
  unfold thirdDifference span_z
  expand_wedge
  ring

lemma no_offsets (h : System k b 0 0 e f 0 0 n u v w)
    (hk : k ≠ 0) (hk' : k ≠ 1) (hf : f ≠ 0) : u = 0 ∧ v = 0 := by
  have hb : b*(k+1) = 0 := by
    rcases kernel_leading h hk hk' hf with hb|⟨hk,_⟩ <;> simp [*]
  have hz (x y : ℝ) : thirdDifference (span_z k b e f n u v x y) = 0 := by
    simp only [thirdDifference,span_zero h hf]
    norm_num
  have hu := hz 0 1
  have hv := hz 1 0
  rw [third_y,hb,zero_add] at hu
  rw [third_x,hb,zero_add] at hv
  simp [mul_eq_zero,hk,sub_ne_zero.mpr hk'] at hu hv
  exact ⟨hu,hv⟩

set_option maxHeartbeats 2500000 in
lemma diagonal_restriction (h : System k 0 0 0 e f 0 0 n 0 0 w)
    (hk : k ≠ 0) (hf : f ≠ 0) (he : e ≠ 0) (hn : n ≠ 0) :
    k = -1 ∧ e = f := by
  have hz : wedge (M k) (N 0 0 0 e f) ![1,k,n] ![0,e,0] = 0 := by
    have hh := h 1 1 ((0-w)/f) 1
    simp only [eqn,mul_zero,zero_mul,one_mul,mul_one,add_zero,zero_add,mul_div_cancel₀ _ hf,
      sub_add_cancel] at hh
    exact hh
  have h₁ : -n*e^3*f*(e-f) = 0 := by
    rw [← show wedge (M k) (N 0 0 0 e f) ![1,k,n] ![0,e,0] 1 =
      -n*e^3*f*(e-f) by expand_wedge; ring,hz]
    rfl
  have h₂ : n*e^2*f*k*(2*e+f*k-f) = 0 := by
    rw [← show wedge (M k) (N 0 0 0 e f) ![1,k,n] ![0,e,0] 2 =
      n*e^2*f*k*(2*e+f*k-f) by expand_wedge; ring,hz]
    rfl
  simp [mul_eq_zero,he,hf,hn,hk] at h₁ h₂
  have htt : f*(k+1) = 0 := by linarith
  exact ⟨by linarith [(mul_eq_zero.mp htt).resolve_left hf],by linarith⟩

theorem System.regular_pencil (h : System k b c d e f 0 0 n u v w)
    (hk : k ≠ 0) (hk' : k ≠ 1) (hf : f ≠ 0) :
    c = 0 ∧ d = 0 ∧ u = 0 ∧ v = 0 ∧
      ((b = 0 ∧ (n = 0 ∨ e = 0)) ∨ (k = -1 ∧ e = f)) := by
  obtain ⟨rfl,rfl⟩ := h.no_kernel_mixing hk hk'
  obtain ⟨rfl,rfl⟩ := no_offsets h hk hk' hf
  refine ⟨rfl,rfl,rfl,rfl,?_⟩
  rcases kernel_leading h hk hk' hf with rfl|hh
  · by_cases hn : n = 0
    · exact Or.inl ⟨rfl,Or.inl hn⟩
    by_cases he : e = 0
    · exact Or.inl ⟨rfl,Or.inr he⟩
    exact Or.inr (diagonal_restriction h hk hf he hn)
  exact Or.inr hh

end Quadratic.Axis
end Heat.Flows
