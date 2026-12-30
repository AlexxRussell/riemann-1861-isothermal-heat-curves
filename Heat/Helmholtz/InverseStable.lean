module

public import Heat.Helmholtz.InverseNest

@[expose] public section

/-! An open neighbourhood of simultaneous persistence. A sextic coming from a real Hessian has no finite roots of multiplicity four. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

open ScalarJet (test liftRoot derivativeFamily)
variable {p : Point} {z : ℂ} {g : Point → ℂ}
  {F : Point → RingC} {A : Bin p} {ι : Type*} {H : ι → Point → RingC}


variable {m l : Scalar} {T : Point → Point}

def Clear (T : Point → Point) (m l : Scalar) (x : Point) :=
  AnalyticAt ℝ T x → AnalyticAt ℝ m x → AnalyticAt ℝ l x →
  ∀ᶠ p in 𝓝 x, T p ≠ 0 → ∀ hm : AnalyticAt ℝ m p, ∀ hl : AnalyticAt ℝ l p,
    (bend (Null.atPoint hm) (Null.atPoint hl)).map (read p) ≠ 0 → Qualified T m l p

lemma clear (T : Point → Point) (m l : Scalar) :
    ∀ᶠ x in residual Point, Clear T m l x := by
  filter_upwards [persist_patch (run m l 0) (run m l 1),
    near_simple (spur T) (fun j : Fin 4 => run m l j.val)]
    with x hf hk hT hm hl
  have he : ∀ᶠ y in 𝓝 x, Tracked (run m l 0) y := by
    filter_upwards [hm.eventually_analyticAt,hl.eventually_analyticAt] with y hm hl
    exact ⟨_,track_run hm hl 0 (by decide)⟩
  have hs : ∀ᶠ y in 𝓝 x, Tracked (spur T) y :=
    hT.eventually_analyticAt.mono fun _ hy => ⟨_,track_spur hy⟩
  filter_upwards [hf he ⟨_,track_run hm hl 1 (by decide)⟩,
    hk hs (fun j => ⟨_,track_run hm hl _ (by omega)⟩)] with y ht hr hn ha hb hi
  refine ⟨?_,ht _ _ (track_run ha hb 0 (by decide)) hi⟩
  exact fun z hz => hr z hz (spur_simple hn hz.1)

end Heat.Helmholtz.Invertible
