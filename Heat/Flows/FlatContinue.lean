module

public import Heat.Flows.FlatCommon
public import Heat.Flows.FlatEigen

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Reduced
open Heat.Helmholtz.Fiber.Order Bivariate

variable {p : Labels} {f g : germs p}


namespace Flat
variable {D L : Coeff p}

variable {U : Set Labels} {u v : Row p} {r s k : germs p} {H : Hessian p}

variable {A B : Labels → Array4} {S : System p} {t : ℝ} {q : Labels}
    {M N : Law} {w : Labels → State}


lemma analytic_entry (ha : AnalyticAt ℝ A q) (i j : Fin 4) :
    AnalyticAt ℝ (fun z => A z i j) q :=
  analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i) j

lemma analytic_row (ha : AnalyticAt ℝ A q) (hm : Analytic M q) (j : Fin 4) :
    AnalyticAt ℝ (fun z => row A M z j) q :=
  (((hm.a.mul (analytic_entry ha 1 j)).add (hm.b.mul (analytic_entry ha 2 j))).add
    (hm.c.mul analyticAt_const)).add (hm.d.mul analyticAt_const)

lemma analytic_mixed (ha : AnalyticAt ℝ A q) (hb : AnalyticAt ℝ B q)
    (d : Labels) (i j : Fin 4) : AnalyticAt ℝ (mixed d A B i j) q := by
  have h (k : Fin 4) := (analytic_entry ha i k).mul (analytic_entry hb k j)
  exact (step_analytic (analytic_entry ha i j) d).add ((((h 0).add (h 1)).add (h 2)).add (h 3))

theorem compatibility_on (hc : IsPreconnected U) (hp : p ∈ U)
    (ha : Represents A S.horizontal) (hb : Represents B S.vertical)
    (ha' : AnalyticOnNhd ℝ A U) (hb' : AnalyticOnNhd ℝ B U) (h : S.parallel) :
    ∀ q ∈ U, Frobenius.Flat (operator A) (operator B) q := by
  intro q hq
  refine compatibility (ha' _ hq) (hb' _ hq) fun i j => ?_
  have h₁ : AnalyticOnNhd ℝ (mixed e₁ B A i j) U := fun _ hz =>
    analytic_mixed (hb' _ hz) (ha' _ hz) _ _ _
  have h₂ : AnalyticOnNhd ℝ (mixed e₂ A B i j) U := fun _ hz =>
    analytic_mixed (ha' _ hz) (hb' _ hz) _ _ _
  exact h₁.eqOn_of_preconnected_of_eventuallyEq h₂ hc hp
    ((actual_curvature ha hb h).mono fun _ hz => hz i j) hq

theorem fits_on (hc : IsPreconnected U) (hp : p ∈ U)
    (ha : Represents A S.horizontal) (hb : Represents B S.vertical)
    (ha' : AnalyticOnNhd ℝ A U) (hb' : AnalyticOnNhd ℝ B U)
    (hm : ∀ z ∈ U, Analytic M z) (hn : ∀ z ∈ U, Analytic N z)
    (hs : S.Normal (M.coeff p) (N.coeff p) t) :
    ∀ q ∈ U, Fits A B M N t q := by
  intro q hq j
  have extend (F : Labels → ℝ) (c : ℝ) (hf : AnalyticOnNhd ℝ F U)
      (he : ∀ᶠ z in 𝓝 p, F z = c) : F q = c :=
    hf.eqOn_of_preconnected_of_eventuallyEq (g := fun _ => c)
      (fun _ _ => analyticAt_const) hc hp he hq
  have he := fits_near ha hb (hm _ hp) (hn _ hp) hs
  refine ⟨extend (fun z => A z 0 j) _ (fun _ hz => analytic_entry (ha' _ hz) _ _)
    (he.mono fun _ hz => (hz j).1),extend (fun z => B z 0 j) _
    (fun _ hz => analytic_entry (hb' _ hz) _ _) (he.mono fun _ hz => (hz j).2.1),?_,?_⟩
  · exact extend (fun z => row A M z j + B z 2 j) 0
      (fun _ hz => (analytic_row (ha' _ hz) (hm _ hz) j).add (analytic_entry (hb' _ hz) _ _))
      (he.mono fun _ hz => (hz j).2.2.1)
  exact extend (fun z => row A N z j) _ (fun _ hz => analytic_row (ha' _ hz) (hn _ hz) j)
    (he.mono fun _ hz => (hz j).2.2.2)

end Flat
end Reduced
end Heat.Flows
