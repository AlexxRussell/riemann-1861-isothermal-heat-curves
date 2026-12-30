module

public import Heat.Helmholtz.RayRank
public import Heat.Helmholtz.Inhabited

@[expose] public section

/-! Every nondegenerate reconstructed germ is represented by a class-five triple on an open ball. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Realize (Domain Solution Preserves Starts Graph Send Transfer Augment extend)
variable {K : Type} {L : SystemN K} {z : K → Batch p}
  {o : Point} {y : K → ℝ} {t : K → germs o}

variable {D : Source p} {φ : Transfer s o}
  {U : Fin 3 → germs o} {a b c : germs o} {T : Coordinate n → germs o}

variable {A B C : Scalar} {μ ν σ : ℝ} {S : Set Point}

lemma Ordinary.rank (h : Ordinary A B C o) (ho : IsOpen S) (hs : IsPreconnected S)
    (hx : o ∈ S) (ht : Triple S A B C μ ν σ) : RankCase S A B C 3 := by
  obtain ⟨hv,ha⟩ := independent_at ho hx h.1 h.2.1 h.2.2.1
  refine ⟨hv,ha,le_antisymm (nonconstant_bound ht ho hs hv) ?_⟩
  apply le_max_of_le_left
  have hw : HasNonzero S (wedge A B) := ⟨o,hx,h.2.2.2⟩
  rw [pairRank,ite_eq_left hw]
  split <;> omega

lemma ball (hA : AnalyticAt ℝ A o) (hB : AnalyticAt ℝ B o) (hC : AnalyticAt ℝ C o)
    (ha : Line.Eigen μ (Null.atPoint hA)) (hb : Line.Eigen ν (Null.atPoint hB))
    (hc : Line.Eigen σ (Null.atPoint hC)) (hd : μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ)
    (hj : Conic.jac ![Null.atPoint hA,Null.atPoint hB,Null.atPoint hC] = 0)
    (hr : Ordinary A B C o) :
    ∃ ε > 0, Triple (Metric.ball o ε) A B C μ ν σ ∧ RankCase (Metric.ball o ε) A B C 3 := by
  have h := Singular.rank_at hA hB hC hr.1 hj
  obtain ⟨ε,hε,hh⟩ := Metric.mem_nhds_iff.mp (h.and ((Singular.eigen_at hA ha).and
    ((Singular.eigen_at hB hb).and (Singular.eigen_at hC hc))))
  have ht : Triple (Metric.ball o ε) A B C μ ν σ := ⟨hd,
    Singular.eigen_on (fun _ h => (hh h).2.1), Singular.eigen_on (fun _ h => (hh h).2.2.1),
    Singular.eigen_on (fun _ h => (hh h).2.2.2),fun _ h => (hh h).1⟩
  exact ⟨ε,hε,ht,hr.rank Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self hε) ht⟩

end Ray

end Heat.Helmholtz.Rational
