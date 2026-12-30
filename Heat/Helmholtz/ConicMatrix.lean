module

public import Heat.Helmholtz.ConicFinite

@[expose] public section

/-! A finite matrix of bounded row tests controls all higher-order tests. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


variable {p : Point} {G : Fin 3 → germs p}

def slotMatrix (F : Slots 26 → Row) : Matrix (Slots 26) (Slots 26) ℂ :=
  Matrix.of fun i j => entry (F i) j

lemma slot_identity : slotMatrix mon = 1 := by
  ext i j
  rw [slotMatrix,Matrix.of_apply,entry_mon,Matrix.one_apply]

lemma slot_decisive (F : Slots 26 → Row) (hb : ∀ i, Bounded 26 (F i))
    (ht : ∀ L, Tests 13 (Conic.roots G) L → ∀ i, L (F i) = 0)
    (hd : (slotMatrix F).det ≠ 0) : Decisive G := by
  apply decisive_finite
  intro L hl s
  let v := fun t : Slots 26 => L (mon t)
  have he : slotMatrix F *ᵥ v = 0 := by
    funext i
    exact (read_dual (hb i) L).symm.trans (ht L hl i)
  have hv : v = 0 := by
    by_contra hn
    exact hd (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v,hn,he⟩)
  exact congrFun hv s

lemma analytic_det {I : Type*} [Fintype I] [DecidableEq I]
    {A : Point → Matrix I I ℂ} (ha : ∀ i j, AnalyticAt ℝ (fun x => A x i j) p) :
    AnalyticAt ℝ (fun x => (A x).det) p := by
  simp only [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ (fun i _ => ha _ _))

end Heat.Helmholtz.Conic
