module

public import Heat.Flows.SpectralCramer
public import Heat.Flows.FlatConnection

@[expose] public section

noncomputable section
namespace Heat.Flows
open Filter Set


namespace Spectral
open Polynomial Module

open Matrix Bivariate Heat.Helmholtz.Fiber.Order Reduced.Flat
open scoped Topology
variable {p : Labels} {A B : Matrix (Fin 4) (Fin 4) (germs p)} {I : Set (Fin 4)}

lemma stable {a : Labels} {T : Table p}
    (h : ∀ i ∈ I, cov a T (A i) ∈ part A I) {v : Row p} (hv : v ∈ part A I) :
    cov a T v ∈ part A I := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,hi,rfl⟩ := hw
    exact h _ hi
  | zero => rw [cov_zero];exact Submodule.zero_mem _
  | add v w _ _ hv hw => rw [cov_add];exact Submodule.add_mem _ hv hw
  | smul c v hv ih =>
    rw [cov_scale]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hv) (Submodule.smul_mem _ _ ih)

lemma specialize {v : Row p} (hv : v ∈ part A I) :
    (fun i => evaluate p (v i)) ∈ part (A.map (evaluate p)) I := by
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i,hi,rfl⟩ := hw
    exact row_mem hi
  | zero =>
    simp only [Pi.zero_apply,map_zero]
    exact Submodule.zero_mem _
  | add v w _ _ hv hw =>
    simp only [Pi.add_apply,map_add]
    exact Submodule.add_mem _ hv hw
  | smul c v _ ih =>
    simp only [Pi.smul_apply,smul_eq_mul,map_mul]
    exact Submodule.smul_mem _ (evaluate p c) ih

lemma stable_all (R : List Bool → Row p) (T : Bool → Table p)
    (v : Bool → Labels) (hnext : ∀ b w, R (b :: w) = cov (v b) (T b) (R w))
    (hu : IsUnit A.det) (h₀ : ∀ i ∉ I, (A.updateRow i (R [])).det = 0)
    (he : ∀ i ∈ I, ∀ b, ∀ j ∉ I, (A.updateRow j (cov (v b) (T b) (A i))).det = 0)
    (w : List Bool) : R w ∈ part A I := by
  induction w with
  | nil => exact cramer hu h₀
  | cons b w ih =>
    rw [hnext]
    exact stable (fun i hi => cramer hu (he i hi b)) ih

end Spectral
end Heat.Flows
