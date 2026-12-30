module

public import Heat.Helmholtz.ConicCover
public import Heat.Helmholtz.ConicSymbol

@[expose] public section

/-! The full-rank test at all isotropic directions is independent of the choice of chart. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Polynomial
open scoped Polynomial


variable {p : Point} {G : Fin 3 → germs p}

structure Intrinsic (G : Fin 3 → germs p) : Prop where
  regular : ∃ w, Isotropic w ∧ detC w G 0 1 2 ≠ 0
  spans : ∀ w, Isotropic w → ∃ i ≤ 6, ∃ j ≤ 6, ∃ k ≤ 6, detC w G i j k ≠ 0

theorem Intrinsic.projective (h : Intrinsic G) : Projective (Conic.roots G) := by
  constructor
  · obtain ⟨w,hw,he⟩ := h.regular
    obtain ⟨s,c,_,rfl⟩ := hw.chart
    intro hz
    unfold leading at hz
    apply he
    rw [detC_scale,←spot_det,hz,map_zero,mul_zero]
  · intro z
    obtain ⟨i,hi,j,hj,k,hk,hm⟩ := h.spans _ (direction_isotropic (some z))
    rw [← spot_det,finite_spot] at hm
    exact ⟨i,hi,j,hj,k,hk,hm⟩
  · obtain ⟨i,hi,j,hj,k,hk,hm⟩ := h.spans _ (direction_isotropic none)
    rw [← spot_det,top_spot] at hm
    exact ⟨i,hi,j,hj,k,hk,natDegree_eq_of_le_of_coeff_ne_zero
      (minor_degree (principal_degree (adj G) i) (principal_degree (adj G) j)
        (principal_degree (adj G) k)) hm⟩

theorem intrinsic_unique {B : Set Point} {a b c d e f : Scalar} {μ ν ρ : ℝ}
    (ho : IsOpen B) (hc : IsPreconnected B) (hx : p ∈ B)
    (ht : Triple B a b c μ ν ρ) (hs : Triple B d e f μ ν ρ)
    (h : Intrinsic (input ho hx ht)) (hj : Agree 12 a b c d e f p) :
    EqOn d a B ∧ EqOn e b B ∧ EqOn f c B :=
  projective_unique ho hc hx ht hs h.projective hj

end Heat.Helmholtz.Conic
