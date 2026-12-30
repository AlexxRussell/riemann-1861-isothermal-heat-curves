module

public import Heat.Helmholtz.RecoveryFrame

@[expose] public section

/-! Two ordinary modes may be relabelled by a shared constant linear matrix, including coordinate shear. -/

noncomputable section
namespace Heat.Helmholtz.Recovery
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm
  zero_iff eq_iff)
open Line (evaluate evaluate_at grad grad_at pack cross_pack dot_pack vanish zero_jet diff_zero
  diff_sum grad_sub lap_diff)
open Umbilic (Vec walk walk_zero walk_add walk_sub walk_mul walk_const grad_mul grad_add
  H H_symm speed)

open Fiber (Ordinary NormalizedLine Submersion profileData FlowEquation)

variable {p : Point} {a b c d e f : Scalar} {C D P Q : Labels → Point}
  {W : Labels → Labels} {F G : Labels → ℝ} {μ ν σ : ℝ} {z : Labels}

def Law.flow (M : Law) (z : Labels) : Labels :=
  ![M.aa*z 0 + M.ab*z 1,M.ba*z 0 + M.bb*z 1]

lemma drift_linear (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hf : AnalyticAt ℝ f p)
    (r s : ℝ) (he : ∀ᶠ y in 𝓝 p, laplacian f y = r*a y+s*b y) :
    Line.lap (Null.atPoint hf) = const p r * Null.atPoint ha + const p s * Null.atPoint hb := by
  let A (i : Fin 3) := anaD (anaD hf (axis i)) (axis i)
  apply (eq_iff (((A 0).add (A 1)).add (A 2))
    (show AnalyticAt ℝ (fun y => r*a y+s*b y) p from
      (analyticAt_const.mul ha).add (analyticAt_const.mul hb))).mpr
  filter_upwards [hf.eventually_analyticAt,he] with y hy hy'
  simpa only [Pi.add_apply,Null.D_axis₂ hy] using (lap_trace hy).symm.trans hy'

lemma actual {M : Law} (h : Ordinary a b p C D M.flow) :
    System M (chart h.toNormalizedLine) := by
  refine ⟨chart_frame _,chart_rate _,?_,?_,table_tracks h.submersion _,table_tracks h.submersion _,
    table_tracks h.submersion _,table_tracks h.submersion _⟩
  · apply drift_linear h.submersion.aa h.submersion.ab h.submersion.aa
    exact h.drift_eq.mono fun _ he => congrFun he 0
  apply drift_linear h.submersion.aa h.submersion.ab h.submersion.ab
  exact h.drift_eq.mono fun _ he => congrFun he 1

def diag (μ ν : ℝ) : Law := ⟨μ,0,0,ν⟩
def shear (μ ν : ℝ) : Law := ⟨μ,0,μ-ν,ν⟩

lemma diag_flow (μ ν : ℝ) : (diag μ ν).flow = Fiber.diagonal μ ν := by
  funext z
  simp [diag,Law.flow,Fiber.diagonal]

lemma shear_flow (μ ν : ℝ) : (shear μ ν).flow = Fiber.sheared μ ν := by
  funext z
  simp only [shear,Law.flow,Fiber.sheared,zero_mul,add_zero]
  rw [show (μ-ν)*z 0+ν*z 1 = μ*z 0+ν*(z 1-z 0) by ring]

structure Patch (M : Law) (a b c : Scalar) (σ : ℝ) (p : Point) where
  C : Labels → Point
  D : Labels → Point
  F : Labels → ℝ
  ordinary : Ordinary a b p C D M.flow
  analytic : AnalyticAt ℝ F (pair a b p)
  formula : c =ᶠ[𝓝 p] F ∘ pair a b
  equation : ∀ᶠ z in 𝓝 (pair a b p), FlowEquation C D M.flow F σ z

variable {M : Law}

def Patch.model (H : Patch M a b c σ p) := chart H.ordinary.toNormalizedLine

lemma Patch.system (H : Patch M a b c σ p) : System M H.model := actual H.ordinary

lemma patch_iff : Nonempty (Patch M a b c σ p) ↔ Fiber.Reduced a b c σ M.flow p := by
  constructor
  · rintro ⟨H⟩
    exact ⟨H.C,H.D,H.F,H.ordinary,H.analytic,H.formula,H.equation⟩
  rintro ⟨C,D,F,ho,hf,hn,he⟩
  exact ⟨⟨C,D,F,ho,hf,hn,he⟩⟩

end Heat.Helmholtz.Recovery
