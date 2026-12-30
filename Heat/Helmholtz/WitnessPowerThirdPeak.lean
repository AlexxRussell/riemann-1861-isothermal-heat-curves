module

public import Heat.Helmholtz.WitnessPowerThirdPlane

@[expose] public section

/-! For nonzero α every lower coefficient drops out of the curvature test. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Power

namespace Third

variable (a : Coeff)

def peak : Peak :=
  ⟨-2*a.α,a.α,-4*a.α,6*a.α,-(2*a.α),-20*a.α^2,0⟩

lemma lead_P : Lead 1 (P a) (-2*a.α) := by
  have h := ((Lead.const 3).up (n:=1) (by decide)).add
    (((Lead.z.times a.α).add ((Lead.const a.β).up (by decide))).times 2)
  have hl := h.times (-1)
  simp only [neg_one_mul] at hl
  exact hl.change (by ring)

lemma lead_u : Lead 3 (u a) (-2*a.α) := by
  have h := ((lead_P a).mul Lead.xx).add ((Lead.z.pow 3).times a.α)
  have hc := h.add (((Lead.z.pow 2).times (3*a.β+6)).up (by decide))
  have hd := (hc.add ((Lead.z.times a.γ).up (by decide))).add
    ((Lead.const a.δ).up (by decide))
  exact ((hd.times 2).add ((lead_P a).up (by decide))).change (by ring)

lemma lead_v : Lead 2 (v a) a.α := by
  have hl := (Lead.xx.times (2*a.α)).times (-1)
  simp only [neg_one_mul] at hl
  have hr := (hl.add ((Lead.z.pow 2).times (3*a.α))).add
    ((Lead.z.times (2*(3*a.β+6))).up (by decide))
  exact (hr.add ((Lead.const a.γ).up (by decide))).change (by ring)

lemma leading : Leading (data a) 2 (peak a) := by
  refine ⟨by decide,lead_u a,lead_v a,?_,?_,Lead.const _,?_,(Lead.const 0).up (by decide)⟩
  · exact ((lead_P a).times 2).change (by unfold peak;dsimp;ring)
  · exact ((Lead.z.times (6*a.α)).add ((Lead.const (2*(3*a.β+6))).up (by decide))).change
      (by unfold peak;dsimp;ring)
  exact ((lead_u a).times (10*a.α)).change (by unfold peak;dsimp;ring)

lemma peak_minor : (peak a).minor 2 = -20*a.α^5 := by
  norm_num [Peak.minor,Peak.WJ,Peak.J,Peak.N,Peak.M,Peak.s,peak]
  ring

theorem nonzero_alpha (h : a.α ≠ 0) : Complete 2 (F a) 4 9 := by
  have hn : (peak a).minor 2 ≠ 0 := by
    rw [peak_minor]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ h)
  have ht := (leading a).complete (tracks a) (profile a) hn
  norm_num at ht
  exact ht

end Third

end Power

end Heat.Helmholtz.Witness
