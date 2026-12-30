module

public import Heat.Flows.HolEvolution
public import Heat.Flows.SplitDifferentiation

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Hol
open Quadratic Split Bivariate
open scoped ContDiff

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {r s : ℝ} {d : Point} {A : Labels → Point}
    {t : ℝ} {x y : Point} {D : Form} {z : Labels} {U : Set Labels} {F : Profile}

variable {f g : Labels → ℝ} {w : ℂ} {j : ℂ → ℂ} {G : ℝ → ℂ → ℂ}

variable {c u : ℝ} {p : Space} {h : Space → ℝ}


def base (c u : ℝ) (z : Labels) : Point := ![c+u*z 0,u/2*z 1,0]

def RealHeat (U : Set Labels) (I : Set ℝ) (c u : ℝ) (F : Profile) : Prop :=
  ∀ t ∈ I, ∀ z ∈ U,
    harmonicAt (F t) z ∧ HasDerivAt (fun τ => F τ z) (R c u (F t) z) t

lemma equations (hf : Good U I F) :
    Equations U I u 0 ![1,0,1] (base c u) F ↔ RealHeat U I c u F := by
  unfold Equations RealHeat
  refine forall_congr' fun t => forall_congr' fun ht => forall_congr' fun z => forall_congr' fun hz => ?_
  have ha := hf.spatial t ht z hz
  rw [and_iff_right (ha.contDiffAt (n := 2)),normal_steps ha,dot₃,dot₃,linear_eval]
  simp only [base,Matrix.cons_val,mul_one,mul_zero,zero_mul,add_zero,harmonicAt]
  have e : step e₁ (step e₁ (F t)) z * (c + u * z 0) +
      2 * step e₁ (step e₂ (F t)) z * (u / 2 * z 1) +
      u * fderiv ℝ (F t) z e₁ = R c u (F t) z := by
    unfold R step
    ring
  rw [e]

lemma J_good (ho : IsOpen U) (hi : IsOpen I) (hf : Good U I F) :
    Good U I (fun t => J c u (F t)) := by
  have hs (r : ℝ) : Good U I (fun _ _ => r) := Good.static fun _ _ => analyticAt_const
  have hz (i : Fin 2) : Good U I (fun _ z => z i) := Good.static fun _ _ =>
    (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) i (n := ω)).contDiffAt.analyticAt
  have hy := hf.direction ho hi e₂
  have hxx := (hf.direction ho hi e₁).direction ho hi e₁
  have hxy := hy.direction ho hi e₁
  exact ((((hs u).mul (hz 1)).mul hxx).sub (((hs c).add ((hs u).mul (hz 0))).mul hxy)).sub
    ((hs u).mul hy)

end Hol
end Heat.Flows
