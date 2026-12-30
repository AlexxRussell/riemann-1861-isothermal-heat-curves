module

public import Heat.Helmholtz.WitnessPowerFifthPlane

@[expose] public section

/-! All four constants drop out of the leading coefficient of the quintic curvature polynomial. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

namespace Power

namespace Fifth

variable (a : Coeff)

def peak : Peak := ⟨-115,35,-300,525,-210,-265650,-24150⟩

lemma lead_H : Lead 2 (H a) (105/2) :=
  ((((Lead.z.pow 2).times (105/2)).add ((Lead.z.times a.β).up (by decide))).add
    ((Lead.const a.α).up (by decide))).change (by norm_num)

lemma lead_G : Lead 4 (G a) (245/4) := by
  have h := ((Lead.z.pow 4).times (245/4)).add (((Lead.z.pow 3).times (7*a.β/3)).up (by decide))
  have hc := h.add (((Lead.z.pow 2).times (7*a.α-15)).up (by decide))
  exact ((hc.add ((Lead.z.times a.γ).up (by decide))).add ((Lead.const a.δ).up (by decide))).change
    (by norm_num)

lemma lead_Hz : Lead 1 (Hz a) 105 :=
  ((Lead.z.times 105).add ((Lead.const a.β).up (by decide))).change (by norm_num)

lemma lead_Gz : Lead 3 (Gz a) 245 := by
  have h := ((Lead.z.pow 3).times 245).add (((Lead.z.pow 2).times (7*a.β)).up (by decide))
  exact ((h.add ((Lead.z.times (2*(7*a.α-15))).up (by decide))).add
    ((Lead.const a.γ).up (by decide))).change (by norm_num)

lemma lead_u : Lead 4 (u a) (-115) := by
  have h := (((Lead.xx.pow 2).times 15).sub (((lead_H a).times 2).mul Lead.xx)).add (lead_G a)
  have hl := (Lead.xx.times 30).sub ((lead_H a).times 2)
  exact ((h.times 4).add (hl.up (by decide))).change (by norm_num)

lemma lead_v : Lead 3 (v a) 35 := by
  have h := (((lead_Hz a).times 2).mul Lead.xx).times (-1)
  simp only [neg_one_mul] at h
  exact (h.add (lead_Gz a)).change (by norm_num)

lemma leading : Leading (data a) 3 peak := by
  refine ⟨by decide,lead_u a,lead_v a,?_,?_,?_,?_,?_⟩
  · have h := (Lead.xx.times 30).sub ((lead_H a).times 2)
    exact ((h.times 4).add ((Lead.const 30).up (by decide))).change (by norm_num [peak])
  · have h := (Lead.xx.times 210).times (-1)
    simp only [neg_one_mul] at h
    exact ((h.add ((lead_H a).times 14)).sub ((Lead.const 30).up (by decide))).change
      (by norm_num [peak])
  · have h := ((lead_Hz a).times 2).times (-1)
    simp only [neg_one_mul] at h
    exact h.change (by norm_num [peak])
  · exact ((((lead_v a).times 330).up (by decide)).add
      (((lead_Hz a).times 22).mul (lead_u a))).change (by norm_num [peak])
  exact ((lead_u a).times 210).change (by norm_num [peak])

lemma peak_minor : peak.minor 4 = -95774175000 := by
  norm_num [Peak.minor,Peak.WJ,Peak.J,Peak.N,Peak.M,Peak.s,peak]

theorem complete : Complete 4 (F a) 16 25 := by
  have ht := (leading a).complete (tracks a) (profile a) (by rw [peak_minor];norm_num)
  norm_num at ht
  exact ht

end Fifth

end Power

end Heat.Helmholtz.Witness
