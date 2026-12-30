module

public import Heat.Weighted.GaussianRank
public import Heat.Weighted.GaussianODE

@[expose] public section

/-! The Gaussian lies outside both alternatives on every nonempty
open space-time box in its domain. It spans throughout the explicit
ball of radius one half about (0,1,0). -/

noncomputable section
namespace Heat.Weighted
open Flows Real Matrix Set Filter
open scoped Topology


variable {B : Set Point} {I : Set ℝ}

theorem pulse_no_envelope (ho : IsOpen B) (hn : B.Nonempty) (hB : B ⊆ upper)
    (hi : IsOpen I) (hi' : I.Nonempty) (ht : I ⊆ Ioi (0:ℝ)) :
    ¬ ParallelEnvelope pulse B I := by
  rintro ⟨α,β,μ,g,hβ,h⟩
  obtain ⟨p,hp,hsp⟩ := exists_nonzero_s ho hn
  let U := B ∩ {x | 0 < s p * s x}
  have ho' : IsOpen U := ho.inter (isOpen_lt continuous_const (by unfold s r; fun_prop))
  have hp' : p ∈ U := ⟨hp,by simpa [sq] using sq_pos_of_ne_zero hsp⟩
  have hU : U ⊆ B := inter_subset_left
  apply no_single_label ho' ⟨p,hp'⟩ (hU.trans hB) (hβ.mono hU)
  intro x hx y hy e
  have he (t) (ht' : t ∈ I) :
      pulse t x - pulse t y = (α x - α y) * exp (μ*t) := by
    rw [h _ ht' _ hx.1,h _ ht' _ hy.1,e]
    ring
  obtain ⟨hH,hs⟩ := pulse_recovers hi hi' ht (hB hx.1) he
  refine ⟨hH,(sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right ?_⟩
  intro hxy
  have hx' : 0 < s p * s x := hx.2
  have hy' : 0 < s p * s y := hy.2
  rw [hxy] at hx'
  linarith only [hx',hy']

theorem pulse_outside (ho : IsOpen B) (hn : B.Nonempty) (hB : B ⊆ upper)
    (hi : IsOpen I) (hi' : I.Nonempty) (ht : I ⊆ Ioi (0:ℝ)) :
    ¬ ParallelEnvelope pulse B I ∧ ¬ ThreeProducts pulse B I := by
  refine ⟨pulse_no_envelope ho hn hB hi hi' ht,?_⟩
  rintro ⟨u,f,g,h⟩
  exact pulse_no_products ho hn hB hi hi' ht h

def exampleBall := ball ![0,1,0] (1/2)

lemma exampleBall_upper : exampleBall ⊆ upper :=
  ball_in_upper (by norm_num)

lemma exampleBall_positive {x : Point} (hx : x ∈ exampleBall) : 0 < s x := by
  have hd : (x 0)^2+(x 1-1)^2+(x 2)^2 < (1/2:ℝ)^2 := by
    have h := hx.2
    simpa [Set.mem_ofPred_eq] using h
  have h₁ : (1/2:ℝ) < x 1 := by
    nlinarith only [hd,sq_nonneg (x 0),sq_nonneg (x 2),sq_nonneg (x 1-1/2)]
  have h₂ : -(1/2:ℝ) < x 2 := by
    nlinarith only [hd,sq_nonneg (x 0),sq_nonneg (x 1-1),sq_nonneg (x 2+1/2)]
  have hr : x 1 ≤ r x := le_of_sq_le_sq (by rw [r_sq]; exact le_add_of_nonneg_left (sq_nonneg _))
    (sqrt_nonneg _)
  unfold s
  linarith only [h₁,h₂,hr]

theorem gaussian_counterexample (hi : IsOpen I) (hi' : I.Nonempty) (ht : I ⊆ Ioi (0:ℝ)) :
    (∀ x ∈ exampleBall, regular H Q x ∧ arcRank H Q exampleBall x = 3 ∧
      globalRank H Q exampleBall x = 3) ∧
    BasicFlow exampleBall I pulse ∧
    (∀ x ∈ exampleBall, Spanning pulse I x) ∧
    ¬ ParallelEnvelope pulse exampleBall I ∧ ¬ ThreeProducts pulse exampleBall I := by
  have ho : IsOpen exampleBall := open_ball _ _
  have hn : exampleBall.Nonempty := ⟨_,mem_ball (by norm_num : (0:ℝ)<1/2)⟩
  exact ⟨fun x hx => ⟨regular_HQ (exampleBall_upper hx),rank_three ho exampleBall_upper hx⟩,
    pulse_basic exampleBall_upper ht,fun x hx => (pulse_spanning hi hi' ht (exampleBall_upper hx)).mpr
      (exampleBall_positive hx).ne',pulse_outside ho hn exampleBall_upper hi hi' ht⟩

end Heat.Weighted
