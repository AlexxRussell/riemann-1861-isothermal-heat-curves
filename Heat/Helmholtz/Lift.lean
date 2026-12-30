module

public import Heat.Helmholtz.Regularity
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

@[expose] public section

/-! Local real analyticity for every classical Helmholtz mode.
Adjoin an elementary one-dimensional solution with the opposite spectral
parameter and restrict the resulting harmonic function to height zero. -/

noncomputable section
namespace Heat.Helmholtz.Reg
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff


def base (x : E) : Point := fun i => x i.castSucc
def embed (x : Point) : E := ![x 0,x 1,x 2,0]
def lift (f : Scalar) (g : ℝ → ℝ) : Field := fun x => f (base x) * g (x 3)

lemma base_embed (x : Point) : base (embed x) = x := by
  funext i
  fin_cases i <;> rfl

lemma base_update (x : E) (i : Fin 3) (t : ℝ) :
    base (Function.update x i.castSucc t) = Function.update (base x) i t := by
  funext j
  fin_cases i <;> fin_cases j <;> rfl

lemma base_last (x : E) (t : ℝ) : base (Function.update x 3 t) = base x := by
  funext i
  fin_cases i <;> rfl

lemma last_update (x : E) (i : Fin 3) (t : ℝ) : Function.update x i.castSucc t 3 = x 3 := by
  fin_cases i <;> rfl

lemma base_smooth : ContDiff ℝ 2 base := by
  unfold base
  fun_prop

lemma embed_analytic (x : Point) : AnalyticAt ℝ embed x := by
  apply ContDiffAt.analyticAt
  apply contDiffAt_pi.mpr
  intro i
  fin_cases i <;> simp [embed] <;> fun_prop

variable {x : E} {f : Scalar} {g : ℝ → ℝ}

lemma lift_diff (hf : DifferentiableAt ℝ f (base x)) (hg : Differentiable ℝ g) :
    DifferentiableAt ℝ (lift f g) x :=
  (hf.comp x (base_smooth.differentiable (by decide) _)).fun_mul
    ((hg (x 3)).comp x (by fun_prop : DifferentiableAt ℝ (fun y : E => y 3) x))

lemma part_space (hf : DifferentiableAt ℝ f (base x)) (hg : Differentiable ℝ g)
    (i : Fin 3) : part i.castSucc (lift f g) x = lift (coordinate i f) g x := by
  apply (part_line (lift_diff hf hg) i.castSucc).unique
  simp only [lift,base_update,last_update]
  exact (partial_at' hf i).mul_const _

lemma part_last (hf : DifferentiableAt ℝ f (base x)) (hg : Differentiable ℝ g) :
    part 3 (lift f g) x = lift f (deriv g) x := by
  apply (part_line (lift_diff hf hg) 3).unique
  simp only [lift,base_last,Function.update_self]
  exact (hg _).hasDerivAt.const_mul _

lemma second_space (hf : ContDiffAt ℝ 2 f (base x)) (hg : Differentiable ℝ g)
    (i : Fin 3) : part i.castSucc (part i.castSucc (lift f g)) x =
    lift (coordinate i (coordinate i f)) g x := by
  have he : part i.castSucc (lift f g) =ᶠ[𝓝 x] lift (coordinate i f) g := by
    filter_upwards [base_smooth.continuous.continuousAt.eventually (hf.eventually (by decide))]
      with y hy
    exact part_space (hy.differentiableAt (by decide)) hg i
  rw [part_congr he,part_space (partial_at_diff hf i) hg i]

lemma second_last (hf : ContDiffAt ℝ 2 f (base x)) (hg : ContDiff ℝ 2 g) :
    part 3 (part 3 (lift f g)) x = lift f (deriv (deriv g)) x := by
  have he : part 3 (lift f g) =ᶠ[𝓝 x] lift f (deriv g) := by
    filter_upwards [base_smooth.continuous.continuousAt.eventually (hf.eventually (by decide))]
      with y hy
    exact part_last (hy.differentiableAt (by decide)) (hg.differentiable (by decide))
  rw [part_congr he,part_last (hf.differentiableAt (by decide)) hg.differentiable_deriv_two]

theorem lap_lift (hf : ContDiffAt ℝ 2 f (base x)) (hg : ContDiff ℝ 2 g) :
    lap (lift f g) x = laplacian f (base x) * g (x 3) + f (base x) * deriv (deriv g) (x 3) := by
  rw [lap,Fin.sum_univ_four,second_last hf hg]
  have h := second_space hf (hg.differentiable (by decide))
  change part (0:Fin 3).castSucc (part (0:Fin 3).castSucc (lift f g)) x +
    part (1:Fin 3).castSucc (part (1:Fin 3).castSucc (lift f g)) x +
    part (2:Fin 3).castSucc (part (2:Fin 3).castSucc (lift f g)) x + _ = _
  rw [h 0,h 1,h 2]
  simp only [lift,laplacian,Pi.add_apply]
  ring

lemma auxiliary (μ : ℝ) :
    ∃ g : ℝ → ℝ, ContDiff ℝ 2 g ∧ g 0 = 1 ∧
      ∀ t, deriv (deriv g) t = -μ*g t := by
  rcases le_total μ 0 with h|h
  · let k := √(-μ)
    have hk : k^2 = -μ := sq_sqrt (neg_nonneg.mpr h)
    refine ⟨fun t => exp (k*t),by fun_prop,by simp,?_⟩
    have he : deriv (fun t => exp (k*t)) = fun t => k*exp (k*t) :=
      funext fun t => (show HasDerivAt (fun s => exp (k*s)) (k*exp (k*t)) t by compute_derivative).deriv
    intro t
    rw [he,← hk]
    exact (show HasDerivAt (fun s => k*exp (k*s)) (k^2*exp (k*t)) t by compute_derivative).deriv
  · let k := √μ
    have hk : k^2 = μ := sq_sqrt h
    refine ⟨fun t => cos (k*t),by fun_prop,by simp,?_⟩
    have he : deriv (fun t => cos (k*t)) = fun t => -k*sin (k*t) :=
      funext fun t => (show HasDerivAt (fun s => cos (k*s)) (-k*sin (k*t)) t by compute_derivative).deriv
    intro t
    rw [he,← hk]
    exact (show HasDerivAt (fun s => -k*sin (k*s)) (-k^2*cos (k*t)) t by compute_derivative).deriv

theorem local_analytic {B : Set Point} {μ : ℝ} {p : Point} (ho : IsOpen B)
    (hf : EigenOn B f μ) (hp : p ∈ B) : AnalyticAt ℝ f p := by
  obtain ⟨g,hg,h₀,he⟩ := auxiliary μ
  have hbase : base (embed p) ∈ B := by rwa [base_embed]
  have hs := hf.1.contDiffAt (ho.mem_nhds hbase)
  have h₂ : ContDiffAt ℝ 2 (lift f g) (embed p) :=
    (hs.comp _ base_smooth.contDiffAt).mul
      (hg.contDiffAt.comp _ (by fun_prop : ContDiffAt ℝ 2 (fun x : E => x 3) (embed p)))
  have hz : ∀ᶠ x in 𝓝 (embed p), lap (lift f g) x = 0 := by
    filter_upwards [base_smooth.continuous.continuousAt (ho.mem_nhds hbase)] with x hx
    rw [lap_lift (hf.1.contDiffAt (ho.mem_nhds hx)) hg,he,hf.2 _ hx]
    ring
  apply ((harmonic_analytic h₂ hz).comp (embed_analytic p)).congr
  refine Eventually.of_forall fun x => ?_
  rw [Function.comp_apply,lift,base_embed]
  change f x * g 0 = _
  rw [h₀,mul_one]

theorem eigen_analytic {B : Set Point} {μ : ℝ} (ho : IsOpen B)
    (hf : EigenOn B f μ) : AnalyticOnNhd ℝ f B :=
  fun _ hp => local_analytic ho hf hp

end Heat.Helmholtz.Reg
