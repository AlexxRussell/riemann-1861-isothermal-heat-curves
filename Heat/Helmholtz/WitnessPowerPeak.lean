module

public import Heat.Helmholtz.WitnessPowerTop

@[expose] public section

/-! A nonzero minor of the leading coefficients forces curvature somewhere on the plane. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

namespace Power

variable {n : ℕ} {d : Data} {e : Peak}

lemma Leading.lWJ (h : Leading d n e) (k : ℕ) : Lead (4*n) (d.WJ k) (e.WJ k) := by
  have hn := h.degree
  have ha := (((h.lv.pow 2).times (3*k)).mul h.lN).cast (by omega : _ = 4*n)
  have hb := ((((h.lM k).mul h.lv).add
    ((h.lu.mul h.lN).cast (by omega))).mul h.ls).cast (by omega : _ = 4*n)
  have hc := ((h.lu.mul h.lv).mul h.lX).cast (by omega : _ = 4*n)
  have hd := (((((h.lv.mul h.lN).up (n:=n+1+(2*n+1)) (by omega)).sub
    (h.lu.mul (h.lM k))).times 2).mul h.ll).cast (by omega : _ = 4*n)
  have he := (h.diff.mul h.lY).cast (by omega : _ = 4*n)
  exact ((((ha.add hb).add hc).add hd).add he).change (by unfold Peak.WJ;ring)

theorem Leading.minor (h : Leading d n e) (k : ℕ) :
    Lead (5*n) (d.minor k) (e.minor k) := by
  have ha := (h.lv.mul (h.lWJ k)).cast (by omega : _ = 5*n)
  have hb := (h.lN.mul (h.lJ k)).cast (by omega : _ = 5*n)
  have hc := (((h.lv.pow 2).times (2*k-2)).mul (h.lJ k)).cast (by omega : _ = 5*n)
  exact (ha.sub hb).add hc

theorem Leading.complete {k : ℕ} {F P Q T : Scalar} (h : Leading d n e)
    (hd : Tracks d k F P Q T) (hp : Profile k F P Q T) (he : e.minor k ≠ 0) :
    Complete k F ((k:ℝ)^2) ((k+1:ℝ)^2) :=
  hd.complete hp ((h.minor k).nonzero he)

end Power

end Heat.Helmholtz.Witness
