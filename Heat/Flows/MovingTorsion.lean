module

public import Heat.Flows.MovingCoordinates

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

variable {P : Space K} {E : Triad K} {S : Frame K}

namespace Coordinates
variable (h : Coordinates P E S)
include h

lemma radial_values {r : K} (hr : E.r = S.O • P.grad r) :
    P.walk E.r r = 1 ∧ P.walk E.d r = 0 ∧ P.walk E.t r = 0 := by
  have z := h.m.nzO
  have he (v : Vec K) : S.O * P.walk v r = v ⬝ᵥ E.r := by
    rw [P.walk_apply,hr,dotProduct_smul,smul_eq_mul]
  refine ⟨mul_left_cancel₀ z ?_,mul_left_cancel₀ z ?_,mul_left_cancel₀ z ?_⟩
  · rw [he,h.m.rr,mul_one]
  · rw [he,h.m.dr,mul_zero]
  · rw [he,h.m.tr,mul_zero]

lemma side_values {s : K} (hs : P.grad s = S.z • E.d) :
    P.walk E.r s = 0 ∧ P.walk E.d s = 1 ∧ P.walk E.t s = 0 := by
  simp [P.walk_apply,hs,dotProduct_smul,h.m.rd,h.m.dd,h.m.td,h.m.nz]

lemma torsion {u v : Vec K} (hu : u = E.r ∨ u = E.d ∨ u = E.t)
    (hv : v = E.r ∨ v = E.d ∨ v = E.t) :
    act (P.walk u) v ⬝ᵥ E.r = act (P.walk v) u ⬝ᵥ E.r ∧
      act (P.walk u) v ⬝ᵥ E.d = act (P.walk v) u ⬝ᵥ E.d := by
  obtain ⟨r,hr⟩ := h.radial
  obtain ⟨s,hs⟩ := h.side
  obtain ⟨ha,hb,hc⟩ := h.radial_values hr
  obtain ⟨hd,he,hf⟩ := h.side_values hs
  have hu' {w : Vec K} (hw : w = E.r ∨ w = E.d ∨ w = E.t) :
      (P.walk w r = 0 ∨ P.walk w r = 1) ∧ (P.walk w s = 0 ∨ P.walk w s = 1) := by
    rcases hw with rfl|rfl|rfl <;> simp [ha,hb,hc,hd,he,hf]
  have h1 := zero_bracket P (hu' hu).1 (hu' hv).1
  have h2 := zero_bracket P (hu' hu).2 (hu' hv).2
  rw [hs,dotProduct_smul,smul_eq_mul] at h2
  constructor <;> apply sub_eq_zero.mp <;> rw [← sub_dotProduct]
  · rw [hr,dotProduct_smul,h1,smul_zero]
  · exact (mul_eq_zero.mp h2).resolve_left h.m.nz

end Coordinates

end Moving
end Heat.Flows
