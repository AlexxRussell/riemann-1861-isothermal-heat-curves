module

public import Heat.Helmholtz.ImageInverse
public import Heat.Flows.FullRank

@[expose] public section

/-! Use the inverse branch to follow the arc at fixed values of the
first two modes, parametrized by the change in height. -/

noncomputable section
namespace Heat.Helmholtz.Hol
open Complex Set Filter
open scoped ComplexConjugate
open scoped Topology ContDiff


open Flows Matrix

variable {h l : ℂ → ℂ} {z : ℂ} {B : Set Point} {α β c t : ℝ}

def lifted (l : ℂ → ℂ) (α β c : ℝ) (z : ℂ) (t : ℝ) :=
  point (l (moving α β z t)) (c+t)

@[simp] lemma lifted_zero (l : ℂ → ℂ) (α β c : ℝ) (z : ℂ) :
    lifted l α β c z 0 = point (l z) c := by simp [lifted]

lemma move_cont (α β : ℝ) (z : ℂ) : Continuous (moving α β z) := by
  unfold moving wave
  fun_prop

lemma move_tendsto (α β : ℝ) (z : ℂ) : Tendsto (moving α β z) (𝓝 0) (𝓝 z) := by
  simpa using (move_cont α β z).tendsto 0

lemma lift_cont (hb : LocalBranch h l (moving α β z t)) :
    ContinuousAt (lifted l α β c z) t :=
  point_cont (hb.1.continuousAt.comp (move_cont α β z).continuousAt)
    (continuousAt_const.add continuousAt_id)

lemma exp_move (α c t : ℝ) :
    Real.exp (α * (c+t)) * Real.exp (-α*t) = Real.exp (α*c) := by
  rw [← Real.exp_add]
  congr 1
  ring

lemma lift_fixed (hb : LocalBranch h l z) (hm : LocalBranch h l (moving α β z t)) :
    firstMode α h (lifted l α β c z t) = firstMode α h (point (l z) c) ∧
    secondMode β h (lifted l α β c z t) = secondMode β h (point (l z) c) := by
  simp only [firstMode,secondMode,mode,lifted,proj_point,hm.2.2.1,hb.2.2.1]
  change Real.exp (α * (c+t)) * (moving α β z t).re = Real.exp (α*c)*z.re ∧
    Real.exp (β * (c+t)) * (moving α β z t).im = Real.exp (β*c)*z.im
  rw [moving_re,moving_im,← mul_assoc,← mul_assoc,exp_move,exp_move]
  exact ⟨rfl,rfl⟩

lemma lift_arc (ho : IsOpen B) (hp : point (l z) c ∈ B)
    (he : ∀ᶠ y in 𝓝 z, LocalBranch h l y) :
    ∀ᶠ t in 𝓝 0, lifted l α β c z t ∈ arc (firstMode α h) (secondMode β h) B (point (l z) c) := by
  have hh := (move_tendsto α β z).eventually he
  exact curve_in_arc ho hp (lifted_zero l α β c z) (hh.mono fun _ h => lift_cont h)
    (hh.mono fun _ h' => lift_fixed he.self_of_nhds h')

lemma gram_scale (hb : LocalBranch h l z) (α c t : ℝ) :
    Real.exp (α*(c+t))^2 * normSq (deriv h (l z)) =
      Real.exp (α*c)^2 * Fct α t / normSq (deriv l z) := by
  rw [hb.reciprocal,← mul_div_assoc,mul_one]
  congr 1
  unfold Fct
  rw [sq,sq,← Real.exp_add,← Real.exp_add,← Real.exp_add]
  congr 1
  ring

lemma mass_from_rank (ho : IsOpen B) (hp : point (l z) c ∈ B)
    (hd : α ≠ β) (he : ∀ᶠ y in 𝓝 z, LocalBranch h l y)
    (hr : arcRank (firstMode α h) (secondMode β h) B (point (l z) c) ≤ 2) :
    TwoWave α β (mass α β (deriv l) z) := by
  let F := fun t => normSq (deriv l (moving α β z t))
  have hF : mass α β (deriv l) z = fun t => (F t:ℂ) := funext fun _ => mul_conj _
  rw [hF]
  refine two_wave_of_arc (γ:=lifted l α β c z)
    (c:=(α*firstMode α h (point (l z) c))^2) (d:=(β*secondMode β h (point (l z) c))^2)
    (i:=Real.exp (α*c)^2) (j:=Real.exp (β*c)^2) hr hd (by positivity) (by positivity) ?_
  filter_upwards [lift_arc (α:=α) (β:=β) ho hp he,(move_tendsto α β z).eventually he]
    with t ht hb
  refine ⟨ht,by simpa [F] using hb.nonzero,?_⟩
  have h' : AnalyticAt ℂ h (proj (lifted l α β c z t)) := by
    rw [lifted,proj_point]
    exact hb.2.1
  rw [mode_gram α β h',(on_arc ht).2.1,(on_arc ht).2.2]
  simp only [lifted,proj_point]
  exact ⟨congrArg (_ + ·) (gram_scale hb α c t),congrArg (_ + ·) (gram_scale hb β c t)⟩

end Heat.Helmholtz.Hol
