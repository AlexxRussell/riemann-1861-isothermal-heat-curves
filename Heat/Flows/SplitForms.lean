module

public import Heat.Flows.RankOneConverse
public import Heat.Flows.KernelSquare

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Quadratic.Axis

/-! A regular pencil after the indefinite member has been selected.
One rotation by 45 degrees puts the remaining nondiagonal case into
a single form covering two cylinders, a Jordan block or a conjugate pair. -/

def product (n : ℝ) (p : Point) := p 0*p 1+n*p 2
def split (k : ℝ) (p : Point) := k*p 0^2+(1-k)*p 1^2+p 2^2

lemma split_flip (k n : ℝ) :
    Move (product n) (split k) (product n) (split (1-k)) := by
  apply Move.source flipXY
  · intro x
    rw [flipXY_act]
    simp [product,mul_comm]
  intro x
  rw [flipXY_act]
  simp only [split,Matrix.cons_val]
  ring

lemma split_real {k : ℝ} (n : ℝ) (hk : 0 < k) (hk' : k < 1) :
    Listed (product n) (split k) := by
  let r := √k
  let s := √(1-k)
  have hr : 0 < r := sqrt_pos.mpr hk
  have hs : 0 < s := sqrt_pos.mpr (sub_pos.mpr hk')
  have hr' : r^2 = k := sq_sqrt hk.le
  have hs' : s^2 = 1-k := sq_sqrt (sub_nonneg.mpr hk'.le)
  have hu : r^2+s^2 = 1 := by linarith
  have hv : r^2+(-s)^2 = 1 := by rwa [neg_sq]
  have hh : r*(-s)-s*r ≠ 0 := by nlinarith [mul_pos hr hs]
  refine Move.finish ?_ (Nine.cylinders r s r (-s) (-(r*s*n)) (r*s*n) hu hv hh)
  refine Move.target (2*r*s) 1 ((r*s*n)^2) (-2*r*s) 1 ((r*s*n)^2)
    (by nlinarith [mul_pos hr hs]) (fun x => ?_) (fun x => ?_)
  · unfold product split RealC.x
    linear_combination x 0^2*hr' + x 1^2*hs'
  · unfold product split RealC.x
    linear_combination x 0^2*hr' + x 1^2*hs'

lemma split_complex {k : ℝ} (n : ℝ) (hk : 1 < k) : Listed (product n) (split k) := by
  let r := √k
  let s := √(k-1)
  have hr : 0 < r := sqrt_pos.mpr (by linarith)
  have hs : 0 < s := sqrt_pos.mpr (by linarith)
  have hr' : r^2 = k := sq_sqrt (by linarith)
  have hs' : s^2 = k-1 := sq_sqrt (by linarith)
  have hne := (mul_pos hr hs).ne'
  refine Move.finish ?_ (Nine.conjugates r s 0 (-(r*s*n)) (by linarith) hne)
  refine Move.target 0 1 (-((r*s*n)^2)) (2*r*s) 0 0 (by nlinarith [mul_pos hr hs])
    (fun x => ?_) (fun x => ?_)
  · unfold product split ComplexC.x
    linear_combination x 0^2*hr' - x 1^2*hs'
  · unfold product split ComplexC.y
    ring

lemma split_positive {k : ℝ} (n : ℝ) (hk : 0 < k) : Listed (product n) (split k) := by
  rcases lt_trichotomy k 1 with hh|rfl|hh
  · exact split_real n hk hh
  · refine Move.finish ?_ (Nine.jordan n)
    apply Move.target 0 1 0 1 0 0 (by norm_num)
    · simp [split,J.r]
    · simp [product,J.h]
  exact split_complex n hh

theorem split_listed (k n : ℝ) : Listed (product n) (split k) := by
  by_cases hk : 0 < k
  · exact split_positive n hk
  exact (split_flip k n).back (split_positive n (by linarith))

end Quadratic.Axis
end Heat.Flows
