module

public import Heat.Helmholtz.SingularLocus
public import Heat.Helmholtz.RankTest

@[expose] public section

/-! Every regular angular representation with the radial equations gives a rank-two ordered Helmholtz triple on an open neighborhood. -/

noncomputable section
namespace Heat.Helmholtz.Singular
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

open Null (germs diff diff_add diff_sub diff_mul diff_const diff_neg)
open Line (evaluate grad_sub)
open Umbilic (Vec walk H speed H_symm grad_add grad_mul walk_zero walk_const
    walk_add walk_sub walk_mul walk_dot transport_add transport_sub transport_smul)
local notation "D" => Umbilic.transport
open Recovery (Model Law System Spatial Agreement Cube Harmonic Kernel metric_formula cube
    strand prior level level_eq lower_grad down same same_mem modI)

open Recovery (Cover ChartType)

variable {p : Point} {μ ν σ κ r s : ℝ} {a b c d e f : Scalar} {B : Set Point}
  {k : ChartType} {X Y : Model p} {M : Law}

open Line (pack dot_pack grad_at cross_pack)

lemma eigen_at (ha : AnalyticAt ℝ a p) (he : Line.Eigen μ (Null.atPoint ha)) :
    ∀ᶠ y in 𝓝 p, AnalyticAt ℝ a y ∧ laplacian a y = μ*a y := by
  let A (i : Fin 3) := anaD (anaD ha (Helmholtz.axis i)) (Helmholtz.axis i)
  have hh := (Null.eq_iff (((A 0).add (A 1)).add (A 2))
    (show AnalyticAt ℝ (fun y => μ*a y) p from analyticAt_const.mul ha)).mp he
  filter_upwards [ha.eventually_analyticAt,hh] with y hy hy'
  refine ⟨hy,(lap_trace hy).trans ?_⟩
  simpa only [Pi.add_apply,Null.D_axis₂ hy] using hy'

lemma rank_at (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hc : AnalyticAt ℝ c p)
    (hr : Flows.regular a b p)
    (he : Line.grad (Null.atPoint hc) ⬝ᵥ direction (Null.atPoint ha) (Null.atPoint hb) = 0) :
    ∀ᶠ y in 𝓝 p, planeRank a b c y := by
  rw [direction,grad_at,grad_at,grad_at,cross_pack,dot_pack,Null.zero_iff] at he
  filter_upwards [he,(anaTangent ha hb).continuousAt.eventually_ne hr] with y hy hy'
  exact Taylor.plane_iff.mpr ⟨hy,Taylor.positive_iff.mpr (Or.inl hy')⟩

lemma pair_on (hp : p ∈ B) (he : Helmholtz.first a b p ≠ 0)
    (hw : ∀ x ∈ B, wedge a b x = 0) : pairRank B a b = 2 := by
  have hv : ¬ HasNonzero B (volume a b) := by
    rintro ⟨y,hy,hn⟩
    exact hn (by rw [volume,hw y hy,zero_dotProduct])
  have hh : ¬ HasNonzero B (wedge a b) := by
    rintro ⟨y,hy,hn⟩
    exact hn (hw _ hy)
  rw [pairRank,ite_eq_right hv,ite_eq_right hh,ite_eq_left (show HasNonzero B _ from ⟨p,hp,he⟩)]

lemma eigen_on (h : ∀ x ∈ B, AnalyticAt ℝ a x ∧ laplacian a x = μ*a x) : EigenOn B a μ :=
  ⟨fun x hx => (h x hx).1.contDiffAt.contDiffWithinAt,fun x hx => (h x hx).2⟩

theorem converse (ha : AnalyticAt ℝ a p) (hb : AnalyticAt ℝ b p) (hc : AnalyticAt ℝ c p)
    (hr : Flows.regular a b p) (hd : μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ)
    (hf : Family ![Null.atPoint ha,Null.atPoint hb,Null.atPoint hc] μ ν σ) :
    ∃ ε > 0, Triple (Metric.ball p ε) a b c μ ν σ ∧ pairRank (Metric.ball p ε) a b = 2 := by
  obtain ⟨m,h,κ,r,s,h₀,he⟩ := hf
  have h₁ := (he 0).affine
  have h₂ := (he 1).affine
  have h₃ := (he 2).affine
  have ht := rank_at ha hb hc hr (h₀.rank h₁ h₂ h₃)
  obtain ⟨hfirst,hw⟩ := line_at ha hb (h₀.line h₁ h₂ ((separate_iff ha hb).mpr hr))
  have ha' := eigen_at ha (h₀.eigen (he 0))
  have hb' := eigen_at hb (h₀.eigen (he 1))
  have hc' := eigen_at hc (h₀.eigen (he 2))
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp (ht.and (hw.and (ha'.and (hb'.and hc'))))
  exact ⟨ε,hε,⟨hd,eigen_on (fun _ h => (hh h).2.2.1),eigen_on (fun _ h => (hh h).2.2.2.1),
    eigen_on (fun _ h => (hh h).2.2.2.2),fun _ h => (hh h).1⟩,
    pair_on (Metric.mem_ball_self hε) hfirst (fun _ h => (hh h).2.1)⟩

end Heat.Helmholtz.Singular
