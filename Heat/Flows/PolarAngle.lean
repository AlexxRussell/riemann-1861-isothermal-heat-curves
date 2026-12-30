module

public import Heat.Weighted.Cylinder
public import Heat.Flows.Glue
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Polar
open Heat.Weighted
open scoped ContDiff

variable {B : Set Point} {p c : Point} {θ : Scalar} {k ρ : ℝ}

/-- A real-valued branch of polar angle on an open set. -/
structure Branch (B : Set Point) (θ : Scalar) : Prop where
  dom : IsOpen B
  away : ∀ p ∈ B, 0 < r p
  ana : AnalyticOnNhd ℝ θ B
  x : ∀ p ∈ B, r p * cos (θ p) = p 0
  y : ∀ p ∈ B, r p * sin (θ p) = p 1

def projection (c p : Point) := c 0 * p 0 + c 1 * p 1
def area (c p : Point) := c 0 * p 1 - c 1 * p 0

def originAngle (c : Point) := Complex.arg ⟨c 0,c 1⟩

def angle (c p : Point) := originAngle c + arctan (area c p / projection c p)

lemma linear_bound (hc : ρ ≤ r c) (hp : p ∈ ball c ρ) : 0 < projection c p := by
  have hm := hp.2
  simp only [mem_ofPred_eq] at hm
  have hr : 0 < ρ := hp.1
  have hs := sq_le_sq₀ hr.le (hr.le.trans hc) |>.mpr hc
  unfold projection
  nlinarith [r_sq c,sq_nonneg (p 2-c 2),sq_nonneg (p 0),sq_nonneg (p 1)]

lemma away_of_projection (h : 0 < projection c p) : 0 < r p := by
  by_contra hn
  have he : r p = 0 := le_antisymm (not_lt.mp hn) (sqrt_nonneg _)
  have hz := r_sq p
  rw [he] at hz
  have hx : p 0 = 0 := by nlinarith [sq_nonneg (p 1)]
  have hy : p 1 = 0 := by nlinarith [sq_nonneg (p 0)]
  simp [projection,hx,hy] at h

lemma origin (hc : 0 < r c) :
    cos (originAngle c) = c 0 / r c ∧ sin (originAngle c) = c 1 / r c := by
  let z : ℂ := ⟨c 0,c 1⟩
  have hm : ‖z‖ = r c := by
    rw [Complex.norm_def]
    simp [Complex.normSq_apply,z,r,sq]
  have hn : z ≠ 0 := norm_pos_iff.mp (hm.symm ▸ hc)
  change cos z.arg = _ ∧ sin z.arg = _
  rw [Complex.cos_arg hn,Complex.sin_arg,hm]
  exact ⟨rfl,rfl⟩

lemma rotated (hc : 0 < r c) (h : 0 < projection c p) :
    r p * cos (angle c p) = p 0 ∧ r p * sin (angle c p) = p 1 := by
  have hp := away_of_projection h
  have hh : √(1 + (area c p / projection c p)^2) = (r c*r p)/projection c p := by
    apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
    have hn := h.ne'
    field_simp
    simp only [projection,area,r_sq]
    ring
  rw [angle,cos_add,sin_add,cos_arctan,sin_arctan,hh,(origin hc).1,(origin hc).2]
  constructor <;> field_simp <;> simp only [projection,area,r_sq] <;> ring

theorem branch (hr : 0 < ρ) (hc : ρ ≤ r c) : Branch (ball c ρ) (angle c) := by
  refine ⟨open_ball _ _,fun _ hp => away_of_projection (linear_bound hc hp),?_,
    fun _ hp => (rotated (hr.trans_le hc) (linear_bound hc hp)).1,
    fun _ hp => (rotated (hr.trans_le hc) (linear_bound hc hp)).2⟩
  intro p hp
  have ht : ContDiffAt ℝ ω (fun z => area c z / projection c z) p :=
    (show ContDiffAt ℝ ω (area c) p by unfold area;fun_prop).div
      (show ContDiffAt ℝ ω (projection c) p by unfold projection;fun_prop)
      (linear_bound hc hp).ne'
  exact (contDiffAt_const.add (contDiff_arctan.contDiffAt.comp p ht)).analyticAt


theorem axis_iff (hr : 0 < ρ) : (∀ p ∈ ball c ρ, 0 < r p) ↔ ρ ≤ r c := by
  constructor
  · intro hw
    by_contra! hn
    have hz : ![0,0,c 2] ∈ ball c ρ := by
      refine ⟨hr,?_⟩
      simp only [mem_ofPred_eq,Matrix.cons_val,zero_sub,sub_self,neg_sq]
      nlinarith [r_sq c,sqrt_nonneg (c 0 ^ 2 + c 1 ^ 2),sq_lt_sq₀
        (show 0 ≤ r c from sqrt_nonneg _) hr.le |>.mpr hn]
    simpa [r] using hw _ hz
  exact fun hc _ hp => away_of_projection (linear_bound hc hp)

lemma Branch.positive (h : Branch B θ) (hc : ∀ p ∈ B, 0 < projection c p) (hp : p ∈ B) :
    0 < c 0*cos (θ p)+c 1*sin (θ p) := by
  apply (mul_pos_iff_of_pos_left (h.away p hp)).mp
  rw [mul_add,mul_left_comm,mul_left_comm (r p) (c 1),h.x _ hp,h.y _ hp]
  exact hc _ hp

end Polar
end Heat.Flows
