module

public import Heat.Flows.SpectralProportion

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

open Matrix
variable {f g : P} {a b : ℝ} {m n j : ℕ}

variable {v u : Vec} {y z : RealRow} {R : Rows} {p : Labels} {U : Set Labels}
    {K : Pick} {r : Words → Vec} {L : Words → RealRow}

variable {x : RealRow} {A B : RealTable}


/-- Frozen first-order system on the four weighted variables.
Only the identity on the initial row will be needed. -/
structure Frozen (A B : RealTable) (L : Words → RealRow) : Prop where
  first : ∀ w, L (false :: w) = L w ᵥ* A
  second : ∀ w, L (true :: w) = L w ᵥ* B
  commute : A * B = B * A
  relation : ∃ a b : ℝ, a • (L [false] ᵥ* A) + b • (L [false] ᵥ* B) = L []

namespace Frozen
variable (h : Frozen A B L)
include h

lemma left (hn : L [] ≠ 0) : L [false] ≠ 0 := by
  obtain ⟨a,b,he⟩ := h.relation
  intro hz
  apply hn
  rw [← he,hz]
  simp

lemma commute_at : L [false] ᵥ* B = L [true] ᵥ* A := by
  rw [h.first,h.second,vecMul_vecMul,vecMul_vecMul,h.commute]

lemma return_to_start (hn : L [] ≠ 0) (hc : L [true] = a • L [false]) :
    ∃ r s : ℝ, L [false] ᵥ* A = r • L [] ∧ L [false] ᵥ* B = s • L [] := by
  obtain ⟨u,v,he⟩ := h.relation
  have hh : L [false] ᵥ* B = a • (L [false] ᵥ* A) := by rw [h.commute_at,hc,smul_vecMul]
  rw [hh,smul_smul,← add_smul] at he
  have ha : u + v*a ≠ 0 := fun hz => hn (by rw [← he,hz,zero_smul])
  have ht : L [false] ᵥ* A = (u+v*a)⁻¹ • L [] := by rw [← he,inv_smul_smul₀ ha]
  exact ⟨_,a*(u+v*a)⁻¹,ht,by rw [hh,ht,smul_smul]⟩

lemma orbit (hn : L [] ≠ 0) (hc : L [true] = a • L [false]) (w : Words) :
    ∃ c : ℝ, L w = c • L [] ∨ L w = c • L [false] := by
  obtain ⟨r,s,hr,hs⟩ := h.return_to_start hn hc
  induction w with
  | nil => exact ⟨1,Or.inl (one_smul _ _).symm⟩
  | cons b w ih =>
    obtain ⟨c,hh⟩ := ih
    cases b
    · rw [h.first]
      rcases hh with hh|hh
      · exact ⟨c,Or.inr (by rw [hh,smul_vecMul,← h.first])⟩
      exact ⟨c*r,Or.inl (by rw [hh,smul_vecMul,hr,smul_smul])⟩
    rw [h.second]
    rcases hh with hh|hh
    · exact ⟨c*a,Or.inr (by rw [hh,smul_vecMul,← h.second,hc,smul_smul])⟩
    exact ⟨c*s,Or.inl (by rw [hh,smul_vecMul,hs,smul_smul])⟩

end Frozen

end Spectral
end Heat.Flows
