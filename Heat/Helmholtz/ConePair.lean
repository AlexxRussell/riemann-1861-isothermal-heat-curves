module

public import Heat.Weighted.Static
public import Heat.Helmholtz.Partition

@[expose] public section

/-! The distinguished rank-three pair H and H exp(s) on the weighted cone.
The plane-rank condition reduces to one ordinary differential equation. -/

noncomputable section
namespace Heat.Helmholtz.Fiber
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Cone

open Weighted

variable {B : Set Point} {x : Point} {f g : ℝ → ℝ} {σ : ℝ}


def mode (f : ℝ → ℝ) (x : Point) := H x*f (s x)

def Oscillator (σ : ℝ) (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ ∀ z, 2 * deriv (deriv f) z = σ*f z

lemma smooth (hx : x ∈ upper) (hf : ContDiffAt ℝ 2 f (s x)) :
    ContDiffAt ℝ 2 (mode f) x :=
  (smooth_H hx).mul (hf.comp x (smooth_s hx))

lemma grad (hx : x ∈ upper) (hf : ContDiffAt ℝ 2 f (s x)) :
    gradient (mode f) x =
      f (s x) • gradient H x + (H x * deriv f (s x)) • gradient s x := by
  have he : heat (fun _ => f) 0 0 = mode f := by ext; simp [heat,mode]
  simpa only [he] using
    grad_heat (F:=fun _ => f) (t:=0) hx hf 0

lemma lap (hx : x ∈ upper) (hf : ContDiffAt ℝ 2 f (s x)) :
    laplacian (mode f) x = H x * (2 * deriv (deriv f) (s x)) := by
  have he : heat (fun _ => f) 0 0 = mode f := by ext; simp [heat,mode]
  simpa only [he] using
    lap_heat (F:=fun _ => f) (t:=0) hx hf 0

lemma Oscillator.eigen (hf : Oscillator σ f) (hB : B ⊆ upper) :
    EigenOn B (mode f) σ := by
  refine ⟨fun x hx => (smooth (hB hx) hf.1.contDiffAt).contDiffWithinAt,fun x hx => ?_⟩
  rw [lap (hB hx) hf.1.contDiffAt,hf.2,mode,mul_left_comm]

lemma eig_H (hB : B ⊆ upper) : EigenOn B H 0 :=
  ⟨fun _ hx => (smooth_H (hB hx)).contDiffWithinAt,fun x hx => by rw [harmonic_H (hB hx),zero_mul]⟩

lemma exp_mode : Oscillator 2 exp := by
  exact ⟨by fun_prop,by simp⟩

lemma independent (hx : x ∈ upper) (hf : ContDiffAt ℝ 2 f (s x))
    (hg : ContDiffAt ℝ 2 g (s x)) :
    regular (mode f) (mode g) x ↔ f (s x)*deriv g (s x)-deriv f (s x)*g (s x) ≠ 0 := by
  rw [regular_transform (grad hx hf) (grad hx hg),and_iff_left (regular_Hs hx),
    show f (s x)*(H x * deriv g (s x)) - H x * deriv f (s x)*g (s x) =
      H x*(f (s x)*deriv g (s x)-deriv f (s x)*g (s x)) by ring,
    ne_eq,mul_eq_zero,or_iff_right (H_pos hx).ne']

lemma independent_H (hx : x ∈ upper) (hf : ContDiffAt ℝ 2 f (s x)) :
    regular H (mode f) x ↔ deriv f (s x) ≠ 0 := by
  have e : mode (fun _ => 1) = H := by ext; simp [mode]
  simpa [e] using independent (f:=fun _ => 1) hx contDiffAt_const hf

lemma submersion (hx : x ∈ upper) : regular H (mode exp) x := by
  rw [independent_H hx exp_mode.1.contDiffAt,Real.deriv_exp]
  exact (exp_pos _).ne'

lemma same (hx : x ∈ upper) : fibre H (mode exp) B x = fibre H Q B x := by
  rw [same_fibres hx]
  ext y
  refine and_congr_right fun _ => and_congr_right fun h => ?_
  rw [mode,mode,h,mul_right_inj' (H_pos hx).ne',exp_injective.eq_iff]

lemma change (hx : x ∈ upper) :
    gradient (mode exp) x = (exp (s x)*(1-s x)) • gradient H x + exp (s x) • gradient Q x := by
  rw [grad hx exp_mode.1.contDiffAt,Real.deriv_exp,grad_Q hx]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma rank (ho : IsOpen B) (hB : B ⊆ upper) (hx : x ∈ B) :
    arcRank H (mode exp) B x = 3 ∧ globalRank H (mode exp) B x = 3 := by
  have hn : 1*exp (s x)-0*(exp (s x)*(1-s x)) ≠ 0 := by simp [exp_ne_zero]
  have h := change_ranks hn (same (B:=B) (hB hx))
    (by intro y _; simp)
    (by
      intro y hy
      rw [same_fibres (hB hx)] at hy
      rw [change (hB hy.1),hy.2.2])
  rw [h.1,h.2]
  exact rank_three ho hB hx

lemma plane (hx : x ∈ upper) (hf : ContDiffAt ℝ 2 f (s x)) :
    planeRank H (mode exp) (mode f) x := by
  apply plane_of_regular (submersion hx)
    (r:=f (s x)-deriv f (s x)) (s:=deriv f (s x)/exp (s x))
  rw [grad hx hf,grad hx exp_mode.1.contDiffAt,Real.deriv_exp]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

end Cone

end Heat.Helmholtz.Fiber
