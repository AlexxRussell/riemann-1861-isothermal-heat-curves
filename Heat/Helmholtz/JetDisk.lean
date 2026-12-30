module

public import Heat.Helmholtz.JetSymmetry

@[expose] public section

/-! The projective symbol test reduces to a compact finite chart. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial


variable {p : Point}

def disk := Metric.closedBall (0:ℂ) 1

lemma disk_compact : IsCompact disk := isCompact_closedBall _ _

lemma disk_rep (t : Option ℂ) : ∃ z ∈ disk, ∃ k, Reflected t (some z) k ∨ t = some z := by
  cases t with
  | none => exact ⟨0,Metric.mem_closedBall_self (by norm_num),-1,Or.inl polar⟩
  | some z =>
    by_cases h : z ∈ disk
    · exact ⟨z,h,0,Or.inr rfl⟩
    simp only [disk,Metric.mem_closedBall,dist_zero_right,not_le] at h
    refine ⟨antipode z,?_,_,Or.inl (antipodal (norm_pos_iff.mp (by linarith)))⟩
    simp only [disk,Metric.mem_closedBall,dist_zero_right,antipode,norm_div,norm_neg,norm_one,
      norm_star]
    exact (div_le_one (by linarith : 0 < ‖z‖)).mpr h.le

lemma disk_test (η : ℝ) (C : Fin 3 → germs p)
    (he : ∀ z ∈ disk, ¬ ((P η C).eval z = 0 ∧ (R η C).eval z = 0)) :
    Ordinary η C := by
  intro t
  by_contra! ht
  obtain ⟨z,hz,k,hh⟩ := disk_rep t
  apply he z hz
  rcases hh with hh|rfl
  · rw [←finite_spot z 4,←finite_spot z 6,hh.P,hh.R,ht.1,ht.2]
    simp
  simpa only [finite_spot] using ht

end Heat.Helmholtz.ScalarJet
