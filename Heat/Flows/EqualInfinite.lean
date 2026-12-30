module

public import Heat.Flows.EqualProbe

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace EqualMetric
open Snapshot Heat.Helmholtz Heat.Helmholtz.Fiber Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b f g F G : Scalar} {x y d w : Point}


open Polynomial Fields Fixed
variable {E : Point → Point → Prop} {ho : IsOpen B} {r : Point} {P Q : ℝ[X]}

namespace Ladder

variable {c l : ℝ} (h : Ladder B a b f c l)

lemma nil (n : ℕ) : (generator h.dom (fibres a b) ^ (n+1)) (h.mode n) = 0 := by
  induction n with
  | zero => simpa using h.ground
  | succ n ih =>
    rw [pow_succ,mul_apply_eq_comp,step,map_smul,ih,smul_zero]

lemma read_mode (x : B) (r : Point) (n : ℕ) :
    probe h.dom (fibres a b) x r (h.mode n) =
      gradient (fun z => f z ^ n) x ⬝ᵥ r := by
  have he : extend B (h.mode n).val =ᶠ[𝓝 x.val] fun z => f z ^ n :=
    (h.dom.eventually_mem x.property).mono fun _ hx => extend_mem _ hx
  exact congrArg (· ⬝ᵥ r) (grad_congr he)

include h in
theorem infinite (hi : IsOpen I) (ht : I.Nonempty) (hx : x ∈ B)
    (hr : gradient f x ⬝ᵥ r ≠ 0) :
    ¬ FiniteDimensional ℝ (traces B (fibres a b) I x r) := by
  intro hf
  obtain ⟨t,ht⟩ := ht
  let z : B := ⟨x,hx⟩
  obtain ⟨P,hP,he⟩ := probe_polynomial (ho := h.dom) hi z r ⟨t,ht⟩ hf
  have hp := h.pos
  have hq := h.strict
  apply hP
  apply no_recurrence (A := generator h.dom (fibres a b)) (z := h.mode)
    (L := probe h.dom _ z r) (h.ground)
  · intro n
    exact ⟨((n:ℝ)+1)*(c*n+l),by positivity,h.step n⟩
  · rw [read_mode]
    have hh : gradient (fun _ => 1) x = 0 := by funext i; simp [gradient,coordinate]
    simp only [pow_zero,z,hh,zero_dotProduct]
  · rw [read_mode]
    simpa using hr
  intro n
  exact he _ ⟨X^(n+1),monic_X.pow _,by rw [map_pow,aeval_X,nil]⟩

end Ladder

theorem Radial.infinite {c : ℝ} (h : Radial B a b f c) (hi : IsOpen I) (ht : I.Nonempty)
    (hx : x ∈ B) (hr : gradient f x ⬝ᵥ r ≠ 0) :
    ¬ FiniteDimensional ℝ (traces B (fibres a b) I x r) :=
  Ladder.infinite (c := c) (l := c)
    ⟨h.dom,h.spatial,fun _ _ => h.square _,fun _ _ => h.lap _,h.pos,h.pos⟩ hi ht hx hr

/-- Every direction with nonzero radial component has infinite trace
rank. The ball may cut an orbit into disconnected pieces. -/
theorem infinite (h : Data B a b) (k : Axis B a b d w) (hw : w ≠ 0)
    (hi : IsOpen I) (ht : I.Nonempty) (hx : x ∈ B)
    (hr : radius d w x ⬝ᵥ r ≠ 0) :
    ¬ FiniteDimensional ℝ (traces B (fibres a b) I x r) := by
  have hp := dot_pos hw
  let H : Radial B a b (rho d w) (4*(w ⬝ᵥ w)^2) :=
    ⟨h.dom,rho_basic h k hw,rho_ana d w,rho_square d w,rho_lap d w,by positivity⟩
  apply H.infinite hi ht hx
  rw [rho_grad,smul_dotProduct,smul_eq_mul]
  exact mul_ne_zero (by positivity) hr

end EqualMetric
end Heat.Flows
