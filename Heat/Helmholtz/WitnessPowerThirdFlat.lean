module

public import Heat.Helmholtz.WitnessLine

@[expose] public section

/-! The first exceptional locus is translation invariant. Its pair rank is one. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Power

namespace Third

variable (a : Coeff)

abbrev second (a : Coeff) := B 2 (F a)
abbrev field (a : Coeff) := tangent A (second a)

lemma anaA (p : Point) : AnalyticAt ℝ A p :=
  Reg.eigen_analytic isOpen_univ (Flows.Cubic.mode_A.onSet _) p (mem_univ _)

lemma anaB (p : Point) : AnalyticAt ℝ (second a) p :=
  Reg.eigen_analytic isOpen_univ ((profile a).second.onSet _) p (mem_univ _)

lemma field₀ (p : Point) : field a p 0 = E 3 p * T a p := by
  rw [field,second,tangent,Flows.Cubic.dA.grad,(profile a).gradient_B,cross_apply]
  simp [E]
  ring

lemma flat_directions (h : flat a) (p : Point) : field a p 0 = 0 ∧ field a p 1 = 0 := by
  have hz : T a p = 0 := by rcases h with ⟨ha,hb,hg⟩;norm_num [T,ha,hb,hg]
  rw [field,second,tangent,Flows.Cubic.dA.grad,(profile a).gradient_B,cross_apply]
  simp [hz]

lemma flat_first (h : flat a) (p : Point) : first A (second a) p = 0 := by
  have hd := D_line (field a p) (anaGram (anaA p) (anaB a p))
  have he (t : ℝ) : Flows.gram A (second a) (p + t • field a p) = Flows.gram A (second a) p := by
    obtain ⟨hx,hy⟩ := flat_directions a h p
    rcases h with ⟨ha,hb,hg⟩
    unfold second
    rw [Flows.gram,Flows.gram,Flows.Cubic.dA.grad,Flows.Cubic.dA.grad,
      (profile a).gradient_B,(profile a).gradient_B]
    norm_num [F,P,Q,T,E,Flows.Cubic.A,ha,hb,hg,hx,hy]
  rw [funext he] at hd
  exact hd.unique (hasDerivAt_const _ _)

theorem flat_rank (h : flat a) (V : Set Point) : pairRank V A (second a) = 1 :=
  rank_one (flat_first a h) _

end Third

end Power

end Heat.Helmholtz.Witness
