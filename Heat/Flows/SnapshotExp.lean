module

public import Heat.Flows.SnapshotCoeff

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Snapshot
open Heat.Helmholtz

variable {B U : Set Point} {I : Set ℝ} {a b f g c : Scalar} {p x : Point} {u : ℝ → Scalar}

section Evolution
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- In homogeneous coordinates the constant term of a spatial
profile is the third coefficient, so one exponential also accounts
for the additive drift. -/
def evolve (A : V →L[ℝ] V) (v : V) (t : ℝ) :=
  NormedSpace.exp (t • A) v

variable {W : ℝ → V} {t : ℝ}

omit [CompleteSpace V] in
lemma evolve_zero (A : V →L[ℝ] V) (v : V) : evolve A v 0 = v := by
  simp [evolve]

lemma evolve_deriv (A : V →L[ℝ] V) (v : V) (s : ℝ) :
    HasDerivAt (evolve A v) (A (evolve A v s)) s := by
  apply ((hasDerivAt_exp_smul_const' A s).clm_apply (hasDerivAt_const s v)).congr_deriv
  rw [map_zero,add_zero]
  rfl

lemma evolve_analytic (A : V →L[ℝ] V) (v : V) (s : ℝ) :
    AnalyticAt ℝ (evolve A v) s := by
  have hs : AnalyticAt ℝ (fun t : ℝ => t • A) s :=
    analyticAt_id.smul analyticAt_const
  have he := (NormedSpace.exp_analytic _).comp hs
  exact ((ContinuousLinearMap.apply ℝ V v).analyticAt _).comp he

theorem evolve_unique (A : V →L[ℝ] V) (hi : IsOpen I)
    (hc : IsPreconnected I) (ht : t ∈ I)
    (hw : ∀ s ∈ I, HasDerivAt W (A (W s)) s) :
    ∃ v, ∀ s ∈ I, W s = evolve A v s := by
  let F := fun s => NormedSpace.exp (s • (-A)) (W s)
  have hd (s) (hs : s ∈ I) : HasDerivAt F 0 s := by
    apply ((hasDerivAt_exp_smul_const (-A) s).clm_apply (hw _ hs)).congr_deriv
    change NormedSpace.exp (s • (-A)) ((-A) (W s)) +
      NormedSpace.exp (s • (-A)) (A (W s)) = 0
    rw [show (-A) (W s) = -(A (W s)) by rfl,map_neg,neg_add_cancel]
  have hh (s) (hs : s ∈ I) : F s = F t :=
    hi.is_const_of_deriv_eq_zero hc
      (fun _ hy => (hd _ hy).differentiableAt.differentiableWithinAt)
      (fun _ hy => (hd _ hy).deriv) hs ht
  refine ⟨F t,fun s hs => ?_⟩
  rw [← hh s hs,evolve]
  change W s = (NormedSpace.exp (s • A) * NormedSpace.exp (s • (-A))) (W s)
  have hm (D : V →L[ℝ] V) :
      D ∈ Metric.eball 0 (NormedSpace.expSeries ℝ (V →L[ℝ] V)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have he := NormedSpace.exp_add_of_commute_of_mem_ball (Commute.refl (s • A)).neg_right
    (hm _) (hm _)
  rw [add_neg_cancel,NormedSpace.exp_zero] at he
  rw [smul_neg]
  exact congrArg (fun D : V →L[ℝ] V => D (W s)) he

end Evolution

variable {t : ℝ}

def action (P Q : Point) : Point →L[ℝ] Point :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 0).smulRight P +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 1).smulRight Q

lemma action_apply (P Q w : Point) : action P Q w = w 0 • P + w 1 • Q := rfl

variable {P Q : Point}

lemma Closed.eval_lap (h : Chart B a b) (e : Closed B a b P Q)
    (w : Point) (hx : x ∈ B) :
    laplacian (eval a b w) x = eval a b (action P Q w) x := by
  unfold eval
  rw [lap_affine (h.left _ hx) (h.right _ hx),e.left hx,e.right hx]
  simp only [eval,action_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem Closed.exponential (h : Chart B a b) (hn : B.Nonempty)
    (e : Closed B a b P Q) (hi : IsOpen I) (hc : IsPreconnected I) (ht : t ∈ I)
    (hu : CaloricOn B I u) (he : ∀ s ∈ I, AffineSpace B a b (u s)) :
    ∃ v, ∀ s ∈ I, EqOn (u s) (eval a b (evolve (action P Q) v s)) B := by
  obtain ⟨w,hw,hd⟩ := affine_coordinates h hn hi hu he
  have hh (s) (hs : s ∈ I) : HasDerivAt w (action P Q (w s)) s := by
    apply (hd s hs).1.congr_deriv
    apply eval_injective h hn
    intro y hy
    rw [← (hd s hs).2 hy,lap_congr ((hw s hs).eventuallyEq_of_mem (h.dom.mem_nhds hy)),
      e.eval_lap h _ hy]
  obtain ⟨v,hv⟩ := evolve_unique _ hi hc ht hh
  exact ⟨v,fun s hs => by rw [← hv s hs]; exact hw s hs⟩


def solution (a b : Scalar) (P Q w : Point) (t : ℝ) :=
  eval a b (evolve (action P Q) w t)

theorem Closed.caloric (h : Chart B a b) (e : Closed B a b P Q)
    (I : Set ℝ) (w : Point) : CaloricOn B I (solution a b P Q w) := by
  intro t _ x hx
  refine ⟨((contDiffAt_const.mul (h.left x hx)).add
    (contDiffAt_const.mul (h.right x hx))).add contDiffAt_const,?_⟩
  unfold solution
  rw [e.eval_lap h _ hx]
  exact eval_deriv (evolve_deriv _ _ _) _ _ _

theorem Closed.classical (h : Chart B a b) (e : Closed B a b P Q)
    (hi : IsOpen I) (w : Point) : ClassicalOn B I (solution a b P Q w) := by
  apply (e.caloric h I w).classical h.dom hi
  intro s _ y hy
  let W := evolve (action P Q) w
  have hw (i) : ContDiffAt ℝ 1 (fun z : ℝ × Point => W z.1 i) (s,y) :=
    (contDiffAt_pi.mp (show ContDiffAt ℝ 1 W s from
      (evolve_analytic _ _ _).contDiffAt) i).comp (s,y) contDiffAt_fst
  have ha : ContDiffAt ℝ 1 (fun z : ℝ × Point => a z.2) (s,y) :=
    ((h.left y hy).of_le (by decide)).comp (s,y) contDiffAt_snd
  have hb : ContDiffAt ℝ 1 (fun z : ℝ × Point => b z.2) (s,y) :=
    ((h.right y hy).of_le (by decide)).comp (s,y) contDiffAt_snd
  exact (((hw 0).mul ha).add ((hw 1).mul hb)).add (hw 2)

end Snapshot
end Heat.Flows
