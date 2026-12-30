module

public import Heat.Flows.JetPiece

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace JetSpace
open Thermal FiniteHeat Snapshot TopologicalSpace

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}
    {x : Point} {t : ℝ} {ho : IsOpen B} {hi : IsOpen I}

open Avoid

variable {a b : Scalar} {p v : Point} {d k : ℕ}


/-- Either affine chart of the real projective line gives a nonzero
representative with one coordinate fixed throughout the chart. -/
theorem slope (ξ : Labels) (hn : ξ ≠ 0) :
    ∃ (e : ℝ → Labels) (f : Labels → ℝ),
      Differentiable ℝ e ∧ ContinuousAt f ξ ∧ (∀ s, e s ≠ 0) ∧
      ∀ᶠ w in 𝓝 ξ, ∃ c : ℝ, c ≠ 0 ∧ e (f w) = c • w := by
  by_cases h : ξ 0 ≠ 0
  · refine ⟨fun s => ![1,s],fun w => w 1 / w 0,?_,?_,?_,?_⟩
    · intro x
      apply differentiableAt_pi.mpr
      intro i
      fin_cases i <;> simp
    · exact (continuous_apply 1).continuousAt.div (continuous_apply 0).continuousAt h
    · exact fun _ he => (one_ne_zero : (1:ℝ) ≠ 0) (congrFun he 0)
    filter_upwards [(continuous_apply 0).continuousAt.eventually_ne h] with w hw
    refine ⟨(w 0)⁻¹,inv_ne_zero hw,?_⟩
    funext i
    fin_cases i <;> simp [hw,div_eq_inv_mul]
  have hg : ξ 1 ≠ 0 := by
    intro he
    exact hn (funext fun i => by fin_cases i <;> simp [not_ne_iff.mp h,he])
  refine ⟨fun s => ![s,1],fun w => w 0 / w 1,?_,?_,?_,?_⟩
  · intro x
    apply differentiableAt_pi.mpr
    intro i
    fin_cases i <;> simp
  · exact (continuous_apply 0).continuousAt.div (continuous_apply 1).continuousAt hg
  · exact fun _ he => (one_ne_zero : (1:ℝ) ≠ 0) (congrFun he 1)
  filter_upwards [(continuous_apply 1).continuousAt.eventually_ne hg] with w hw
  refine ⟨(w 1)⁻¹,inv_ne_zero hw,?_⟩
  funext i
  fin_cases i <;> simp [hw,div_eq_inv_mul]

def base (z : Point) : Labels := ![z 0,z 1]

lemma base_diff (x : Point) : DifferentiableAt ℝ base x := by
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i <;> simp [base] <;> fun_prop

lemma base_join (q : Labels) (s : ℝ) : base (join q s) = q := by
  funext i
  fin_cases i <;> rfl

lemma project_cont (h : Chart B a b) (hp : p ∈ B) (v : Point) :
    ContinuousAt (fun z : Point × Point => Fixed.projection a b z.1 z.2) (p,v) := by
  have hf : ContDiffAt ℝ 2 (pair a b) p := by
    apply contDiffAt_pi.mpr
    intro i
    fin_cases i
    · exact h.left _ hp
    exact h.right _ hp
  have hg : ContinuousAt (fun z : Point × Point => fderiv ℝ (pair a b) z.1 z.2) (p,v) :=
    ((hf.continuousAt_fderiv (by decide)).comp (f := Prod.fst) (x := (p,v))
      continuousAt_fst).clm_apply continuousAt_snd
  apply hg.congr
  filter_upwards [continuousAt_fst.preimage_mem_nhds (h.dom.mem_nhds hp)] with z hz
  exact congrFun (Fixed.derivative (h.left _ hz) (h.right _ hz)) _

end JetSpace
end Heat.Flows
