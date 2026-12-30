module

public import Heat.Flows.RadialRealize

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}


namespace RadialModes
variable {κ μ ν η α β δ A₀ B₀ : ℝ} {l m n : ℝ → ℝ}

def response (κ δ : ℝ) (M : ℝ → ℝ → ℝ) (t s : ℝ) := pulse κ t s + δ*M t s

lemma response_good (hm : Good J I M) (κ δ : ℝ) : Good J I (response κ δ M) :=
  (pulse_good κ).add ((Good.static (g := fun _ => δ) (fun _ _ => analyticAt_const)).mul hm)

lemma response_heat (hm : Good J univ M) (hs : s ∈ J) (hp : 0 < s)
    (h : time M t s = radial (fun r => κ/r) (M t) s + δ*M t s) (u : ℝ) :
    time (response κ u M) t s = radial (fun r => κ/r) (response κ u M t) s + (u*δ)*M t s := by
  have hl : Good J univ (pulse κ) := pulse_good κ
  have ht := mem_univ t
  have he : time (response κ u M) t s = time (pulse κ) t s + u * time M t s :=
    ((hl.has_time ht hs).add ((hm.has_time ht hs).const_mul u)).deriv
  rw [he,h,pulse_equation (g := fun r => κ/r) (by field_simp : s * (κ/s) = κ)]
  unfold response
  rw [linear _ (hl.spatial _ ht _ hs) (hm.spatial _ ht _ hs)]
  ring

lemma response_active (hi : IsOpen I) (ht : I.Nonempty) (hk : 0 ≤ κ)
    (hl : AnalyticAt ℝ l s) (hm : AnalyticAt ℝ m s) (hn : l s ≠ 0 ∨ m s ≠ 0)
    (hs : 0 < s) (d ν v : ℝ) :
    active I (response κ d (mode ν l m)) (mode ν l m) s v := by
  apply active_of_modes (A := 6*s^5) (B := 24*(5+κ)*s^3) (C := 24*(5+κ)*(3+κ)*s)
    (G := (d+v)*deriv l s) (H := (d+v)*deriv m s) (k := ν)
    hi ht (fun _ _ => rfl) hn _ (by positivity)
  intro t _
  have ha := (pulse_good (I := univ) (J := univ) κ).spatial t (mem_univ _) s (mem_univ _)
  have hb : AnalyticAt ℝ (mode ν l m t) s :=
    analyticAt_const.mul (hl.add (analyticAt_const.mul hm))
  have he : deriv (response κ d (mode ν l m) t) s =
      deriv (pulse κ t) s + d*deriv (mode ν l m t) s :=
    (ha.differentiableAt.hasDerivAt.add (hb.differentiableAt.hasDerivAt.const_mul d)).deriv
  rw [row,he,pulse_space,mode_space hl hm]
  ring

end RadialModes
end Transnormal
end Heat.Flows
