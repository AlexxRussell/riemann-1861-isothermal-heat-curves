module

public import Heat.Helmholtz.JetWeight

@[expose] public section

/-! The scalar quadratic is nonzero on the null cone at every ordinary scalar solution, including double-root points. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Cylinder (Spec Data)
variable {s : Spec} {p : Point} {r t : Scalar} {G H : ℝ → ℝ} {U B : Set Point}


lemma Solution.nonzero (h : Solution s r G p) : P s.η (coupling h.field h.field) ≠ 0 := by
  intro hz
  obtain ⟨t,ht⟩ := parallel_speed (A := h.field) hz
  have hs : gradient (speedSq r) p = t • gradient r p := by
    funext i
    have he := ht i
    change evaluate p (Line.grad (kinetic (Null.atPoint h.data.label)) i) =
      t * evaluate p (Line.grad (Null.atPoint h.data.label) i) at he
    rw [h.kinetic_at,grad_at,grad_at] at he
    exact he
  exact h.data.speed_regular h.self_of_nhds.2.1
    (by rw [hs,map_smul,cross_self,smul_zero])

lemma Solution.short (h : Solution s r G p) (z : ℂ)
    (hf : (P s.η (coupling h.field h.field)).eval z = 0)
    (hg : (P s.η (coupling h.field h.field)).derivative.eval z = 0) :
    (P s.η (coupling h.field h.field)).derivative.derivative.eval z ≠ 0 :=
  fun he => symmetric_not_triple (symmetric_four _ _) h.nonzero (P_degree _ _) z
    (triple_factor hf hg he)

end Heat.Helmholtz.ScalarJet
