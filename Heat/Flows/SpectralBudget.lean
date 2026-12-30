module

public import Heat.Flows.SpectralMaximal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

variable {N M : Space} {d a : P} {x y : Vec}

open Matrix
variable {A B : Matrix (Fin 4) (Fin 4) P} {D : Finset (Fin 4)}

namespace Frame
variable (s : Frame N)

lemma finite_of_full (ha : ∀ i, A i ∈ N) (hn : A.det ≠ 0) : s.free = 0 := by
  by_contra hh
  obtain ⟨j,hj⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hh : 0 < s.free)
  have hz := (Finset.mem_filter.mp hj).2
  let B := Matrix.of fun i k => s.b.repr (A i) k
  let C := Matrix.of fun i k => s.b i k
  have he : A = B*C := by
    apply Matrix.ext
    intro i k
    rw [Matrix.mul_apply]
    have he := congrFun (s.b.sum_repr (A i)) k
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
    exact he.symm
  have hb : B.det = 0 := by
    apply det_eq_zero_of_column_eq_zero j
    intro i
    exact zero_dvd_iff.mp (hz ▸ s.divides _ (ha i) j)
  apply hn
  rw [he,det_mul,hb,zero_mul]

theorem budget_of_det (h : Maximal N D A) (ha : ∀ j ∉ D, A j ∈ N)
    (hn : A.det ≠ 0) (hb : A.det.natDegree ≤ 6) (hl : D.Nonempty → A.det.natDegree ≤ 5) :
    s.Budget := by
  have hu := Polynomial.natDegree_le_of_dvd (s.maximal_det h ha) hn
  rw [s.degree] at hu
  refine ⟨hu.trans hb,fun hf => hu.trans (hl ?_)⟩
  by_contra he
  have hz := s.finite_of_full (fun i => ha i (fun hi => he ⟨i,hi⟩)) hn
  exact hf.ne hz.symm

theorem transfer (t : Frame M)
    (h : ∀ d : P, d ≠ 0 → finrank ℝ (Null N d) = finrank ℝ (Null M d)) :
    s.Budget ↔ t.Budget := by
  obtain ⟨hf,ht⟩ := s.invariant t h
  rw [Budget,Budget,hf,ht]

end Frame

end Spectral
end Heat.Flows
