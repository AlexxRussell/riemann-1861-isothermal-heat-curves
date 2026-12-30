module

public import Heat.Helmholtz.RayClass

@[expose] public section

/-! Identity of every coordinate at the recovered analytic chart, with the ordered modes, eigenvalues and rank prescribed. -/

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

def Local (n : ℕ) : Result (Coordinate n) := fun o y T =>
  ∃ A B C : Scalar, ∃ hA : AnalyticAt ℝ A o, ∃ hB : AnalyticAt ℝ B o, ∃ hC : AnalyticAt ℝ C o,
    entries n (frequency y) ![Null.atPoint hA,Null.atPoint hB,Null.atPoint hC] = T ∧
    Ordinary A B C o ∧ ∃ ε > 0,
      Triple (Metric.ball o ε) A B C (frequency y 0) (frequency y 1) (frequency y 2) ∧
      RankCase (Metric.ball o ε) A B C 3

lemma Represents.local_modes {y : Coordinate n → ℝ} (h : Represents φ D n T)
    (hm : ∀ j, evaluate o (T j) = y j) (hg : evaluate o (gate n o T) ≠ 0) : Local n o y T := by
  obtain ⟨A,hA,ha⟩ := Null.rep (modes T 0)
  obtain ⟨B,hB,hb⟩ := Null.rep (modes T 1)
  obtain ⟨C,hC,hc⟩ := Null.rep (modes T 2)
  have he : modes T = ![Null.atPoint hA,Null.atPoint hB,Null.atPoint hC] := by
    funext i
    fin_cases i
    · exact ha.symm
    · exact hb.symm
    exact hc.symm
  rw [gate,he] at hg
  obtain ⟨hd,hr⟩ := (detect hA hB hC (μ:=frequency y 0) (ν:=frequency y 1) (σ:=frequency y 2)
    (r:=rates T) (hm _) (hm _) (hm _)).mp hg
  refine ⟨A,B,C,hA,hB,hC,by rw [←he];exact h.entries hm,hr,?_⟩
  exact ball hA hB hC (ha.symm ▸ h.eigen hm 0) (hb.symm ▸ h.eigen hm 1)
    (hc.symm ▸ h.eigen hm 2) hd (by rw [←he];exact h.jac) hr

theorem recover_local (h : Closed (state D n)) (hg : Good (readAt p) (gateAt D)) :
    Checked (state D n) (gate n) (Local n) :=
  checked h (gate_carries _ _) hg
    (fun hh hm ht => (show Represents _ D n _ from hh).local_modes hm ht)

end Ray

end Heat.Helmholtz.Rational
