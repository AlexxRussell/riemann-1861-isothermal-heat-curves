module

public import Heat.Helmholtz.JetTransfer

@[expose] public section

/-! Each branch of the analytic root alternative provides a valid scalar cell at every interior point. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Conic Polynomial
open scoped Polynomial

open Cylinder (Spec Data)
variable {s : Spec} {p : Point} {r t : Scalar} {G H : ℝ → ℝ} {U B : Set Point}


variable {g : Point → ℂ}

lemma clear_cell (h : Solution s r G p) (he : Clear (poly s r G) (rad s r G) disk p) :
    Cell.ordinary.Valid h.field := by
  apply disk_test
  intro z hz
  rw [←h.poly_eq,←h.rad_eq]
  exact he z hz

lemma simple_cell (h : Solution s r G p) (hg : simpleAt (poly s r G) g p)
    (he : ∀ᶠ y in 𝓝 p, common (poly s r G) (rad s r G) y (g y)) :
    (Cell.simple (g p)).Valid h.field := by
  refine ⟨complexAt hg.1,read_complexAt _,?_,?_,?_⟩
  · exact transfer (square_at h) (complexAt_uses hg.1) (coherent_quad p) (he.mono fun _ hy => hy.1)
  · exact transfer (cube_at h) (complexAt_uses hg.1) (coherent_cube p) (he.mono fun _ hy => hy.2)
  rw [←eval_map_apply,←derivative_map,map_pol,←map_ofNat (C : ℂ →+* RingC) 4,
    derivative_C_mul,eval_mul,eval_C,←h.poly_eq,read_complexAt]
  exact mul_ne_zero (by norm_num) hg.2

lemma double_cell (h : Solution s r G p) (hg : simpleAt (derivativeFamily (poly s r G)) g p)
    (he : ∀ᶠ y in 𝓝 p, common (derivativeFamily (poly s r G)) (poly s r G) y (g y)) :
    (Cell.double (g p)).Valid h.field := by
  refine ⟨complexAt hg.1,read_complexAt _,?_,?_,?_⟩
  · exact transfer (square_at h) (complexAt_uses hg.1) (coherent_quad p) (he.mono fun _ hy => hy.2)
  · rw [Field.pol,deriv_contract]
    apply transfer (square_at h) (complexAt_uses hg.1) (coherent_quad p).derivative
    filter_upwards [he] with y hy
    rw [←varying_derivative]
    exact hy.1
  rw [←eval_map_apply,←derivative_map,←derivative_map,map_pol,
    ←map_ofNat (C : ℂ →+* RingC) 4,derivative_C_mul,derivative_C_mul,eval_mul,eval_C,
    ←h.poly_eq,read_complexAt]
  exact mul_ne_zero (by norm_num) hg.2

end Heat.Helmholtz.ScalarJet
