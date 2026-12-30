module

public import Heat.Helmholtz.Orbits
public import Heat.Helmholtz.Frame3

@[expose] public section

/-! Circular sections through a screw axis. The formulas include the centre, so
regularity at radius zero is inherited from the original scalar field. -/

noncomputable section
namespace Heat.Helmholtz.Cyl
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

def ray (u v : Point) (θ : ℝ) : Point := cos θ • u + sin θ • v

def az (u v : Point) (θ : ℝ) : Point := (-sin θ) • u + cos θ • v

def rim (x u v : Point) (r θ : ℝ) : Point := x + r • ray u v θ

variable {u v w o x : Point} {r θ h q : ℝ}

lemma turn_u (F : Frame3 u v w) : w ⨯₃ u = v := by
  rw [← F.oriented,cross_cross_eq_smul_sub_smul,F.uu,F.vu,one_smul,zero_smul,sub_zero]

lemma turn_v (F : Frame3 u v w) : w ⨯₃ v = -u := by
  rw [← F.oriented,cross_cross_eq_smul_sub_smul,F.uv,F.vv,one_smul,zero_smul,zero_sub]

lemma turn_ray (F : Frame3 u v w) (θ : ℝ) : w ⨯₃ ray u v θ = az u v θ := by
  simp only [ray,az,map_add,map_smul,turn_u F,turn_v F,smul_neg,neg_smul]
  abel

lemma turn_az (F : Frame3 u v w) (θ : ℝ) : w ⨯₃ az u v θ = -ray u v θ := by
  rw [ray,az,map_add,map_smul,map_smul,turn_u F,turn_v F,smul_neg,neg_smul]
  abel

lemma ray_frame (F : Frame3 u v w) (θ : ℝ) : Frame3 (ray u v θ) (az u v θ) w := by
  rw [← turn_ray F]
  apply Frame3.make F.nn
  · simp only [ray,add_dotProduct,dotProduct_add,dotProduct_smul,smul_dotProduct,
      smul_eq_mul,F.uu,F.vv,F.uv,F.vu]
    nlinarith [sin_sq_add_cos_sq θ]
  simp [ray,add_dotProduct,smul_dotProduct,F.un,F.vn]

lemma ray_periodic (u v : Point) : Function.Periodic (ray u v) (2*π) :=
  fun θ => by simp [ray]

lemma az_periodic (u v : Point) : Function.Periodic (az u v) (2*π) :=
  fun θ => by simp [az]

lemma rim_periodic (x u v : Point) (r : ℝ) : Function.Periodic (rim x u v r) (2*π) :=
  fun θ => by simp [rim,ray]

lemma d_ray (u v : Point) (θ : ℝ) : HasDerivAt (ray u v) (az u v θ) θ :=
  ((hasDerivAt_cos θ).smul_const u).add ((hasDerivAt_sin θ).smul_const v)

lemma d_az (u v : Point) (θ : ℝ) : HasDerivAt (az u v) (-ray u v θ) θ := by
  apply (((hasDerivAt_sin θ).neg.smul_const u).add
    ((hasDerivAt_cos θ).smul_const v)).congr_deriv
  simp [ray,add_comm]

lemma d_angle (x u v : Point) (r θ : ℝ) :
    HasDerivAt (rim x u v r) (r • az u v θ) θ :=
  ((d_ray u v θ).const_smul r).const_add x

lemma d_radius (x u v : Point) (r θ : ℝ) :
    HasDerivAt (fun s => rim x u v s θ) (ray u v θ) r := by
  have he := ((hasDerivAt_id' r).smul_const (ray u v θ)).const_add x
  rw [one_smul] at he
  exact he

lemma spin_rim (F : Frame3 u v w) (o : Point) (h r θ : ℝ) :
    w ⨯₃ (rim (o + h • w) u v r θ - o) = r • az u v θ := by
  rw [rim,show o + h • w + r • ray u v θ - o = h • w + r • ray u v θ by abel,
    map_add,map_smul,map_smul,cross_self,smul_zero,zero_add,turn_ray F]

lemma rim_orbit (F : Frame3 u v w) (o : Point) (q h r θ t : ℝ) :
    (Generator.screw o w q).orbit (rim (o + h • w) u v r θ) t =
      rim (o + (h + t*q) • w) u v r (θ+t) := by
  rw [Generator.orbit,spin_rim F,map_smul,turn_az F]
  funext i
  simp only [rim,ray,az,Pi.add_apply,Pi.smul_apply,Pi.neg_apply,smul_eq_mul,
    sin_add,cos_add]
  ring

end Heat.Helmholtz.Cyl
