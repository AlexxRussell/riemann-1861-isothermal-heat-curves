module

public import Heat.Helmholtz.ConstantPair

@[expose] public section

/-! A regular pair gives a genuine rank-three Helmholtz triple on a ball. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ConstantMode
open Null (germs)
open Line (evaluate)
open Realize (Send Transfer)
variable {Ω I : Type} {p : Ω → Point} {o : Point}
  {s : I → Batch p} {φ : Transfer s o}
  {f g : Batch p} {u v : germs o} {a b : Scalar} {μ ν σ c : ℝ}

def Local (μ ν σ c : ℝ) (u v : germs o) :=
  ∃ a b, Fibre.Shows a u ∧ Fibre.Shows b v ∧ ∃ ε > 0,
    Triple (Metric.ball o ε) a b (fun _ => c) μ ν σ ∧ pairRank (Metric.ball o ε) a b = 3 ∧
      ∀ y ∈ Metric.ball o ε, Flows.regular a b y ∧ wedge a b y ≠ 0

lemma Pair.localize (h : Pair μ ν σ c u v) : Local μ ν σ c u v := by
  obtain ⟨a,ha,rfl⟩ := Null.rep u
  obtain ⟨b,hb,rfl⟩ := Null.rep v
  have hc : AnalyticAt ℝ (fun _ : Point => c) o := analyticAt_const
  have hr := (guard_at ha hb).mp h.regular
  have hrank := Singular.rank_at ha hb hc hr.1
    (by change Line.grad (Null.const o c) ⬝ᵥ _ = 0;rw [Umbilic.grad_const,zero_dotProduct])
  have he := h.plane
  rw [volume_at,Null.zero_iff] at he
  have hn : ∀ᶠ y in 𝓝 o, Flows.regular a b y ∧ wedge a b y ≠ 0 :=
    ((anaTangent ha hb).continuousAt.eventually_ne hr.1).and
      ((anaWedge ha hb).continuousAt.eventually_ne hr.2)
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp (hn.and (he.and (hrank.and
    ((Singular.eigen_at ha h.first).and ((Singular.eigen_at hb h.second).and
      (Singular.eigen_at hc (constant_eigen o h.constant)))))))
  refine ⟨a,b,⟨ha,rfl⟩,⟨hb,rfl⟩,ε,hε,
    ⟨h.distinct,Singular.eigen_on (fun _ hy => (hh hy).2.2.2.1),
      Singular.eigen_on (fun _ hy => (hh hy).2.2.2.2.1),
      Singular.eigen_on (fun _ hy => (hh hy).2.2.2.2.2),fun _ hy => (hh hy).2.2.1⟩,
    ?_,fun _ hy => (hh hy).1⟩
  have hv : ¬ HasNonzero (Metric.ball o ε) (Helmholtz.volume a b) :=
    fun ⟨_,hy,hv⟩ => hv (hh hy).2.1
  rw [pairRank,ite_eq_right hv,ite_eq_left
    (show HasNonzero (Metric.ball o ε) (wedge a b) from ⟨o,Metric.mem_ball_self hε,hr.2⟩)]

end ConstantMode

end Heat.Helmholtz.Rational
