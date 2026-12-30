module

public import Heat.Flows.SpectralFrozen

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


lemma annihilator (hx : x 0 = 0 ∧ x 3 = 0) (hy : y 1 = 0 ∧ y 2 = 0)
    (hn : y ≠ 0) : ∃ w : RealRow, w ≠ 0 ∧ x ⬝ᵥ w = 0 ∧ y ⬝ᵥ w = 0 := by
  let w : RealRow := ![y 3,0,0,-y 0]
  refine ⟨w,?_,?_,?_⟩
  · intro hw
    have h₀ : -y 0 = 0 := congrFun hw 3
    have h₃ : y 3 = 0 := congrFun hw 0
    exact hn (by funext i;fin_cases i <;> simp [neg_eq_zero.mp h₀,h₃,hy.1,hy.2])
  · simp [dotProduct,Fin.sum_univ_four,w,hx.1,hx.2]
  simp [dotProduct,Fin.sum_univ_four,w]
  ring

lemma Best.perp (h : Best R U K) (hp : p ∈ U) (hk : 12 ≤ total K)
    (hl : LeadingRows (R p) L) (hf : Frozen A B L) :
    ∃ y : RealRow, y ≠ 0 ∧ ∀ w, L w ⬝ᵥ y = 0 := by
  by_cases h₀ : L [] = 0
  · have h' (w : Words) : L w = 0 := by
      induction w with
      | nil => exact h₀
      | cons b w ih =>
        cases b
        · rw [hf.first,ih,zero_vecMul]
        rw [hf.second,ih,zero_vecMul]
    exact ⟨axis 0,by simp [axis],fun w => by rw [h',zero_dotProduct]⟩
  have ho := (hl []).odd
  have he := (hl [false]).even
  have hn := hf.left h₀
  obtain ⟨c,hc⟩ := proportion _ _ _ ho he (hl [true]).even (h.project hp hl hk) h₀ hn
  obtain ⟨y,hy,h₁,h₂⟩ := annihilator ho he hn
  refine ⟨y,hy,fun w => ?_⟩
  obtain ⟨b,hb|hb⟩ := hf.orbit h₀ hc w
  · rw [hb,smul_dotProduct,h₁,smul_zero]
  rw [hb,smul_dotProduct,h₂,smul_zero]

lemma singular (w : RealRow) (hn : w ≠ 0) (h : ∀ i, A i ⬝ᵥ w = 0) : A.det = 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
  exact det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors (v := w) (funext h)
    (i := i) (mem_nonZeroDivisors_iff_ne_zero.mpr hi)

end Spectral
end Heat.Flows
