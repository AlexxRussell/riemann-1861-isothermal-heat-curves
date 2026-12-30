module

public import Heat.Helmholtz.InverseAll

@[expose] public section

/-! A nonzero linear form cannot vanish at three distinct projective points of the isotropic conic. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

variable {p : Point} {G : Fin 3 → germs p} {s : Sheet G}
  {a z b : ℂ} {q u v w : Direction}


open scoped ComplexOrder

lemma star_iso (hw : Isotropic w) : Isotropic (star w) := by
  refine ⟨by simpa using hw.1,?_⟩
  rw [star_dotProduct_star,hw.2,star_zero]

lemma star_pair (hw : Isotropic w) : star w ⬝ᵥ w ≠ 0 := by
  intro hz
  exact hw.1 (dotProduct_star_self_eq_zero.mp hz)

lemma star_pair_ne (h : v ⬝ᵥ w ≠ 0) : star v ⬝ᵥ star w ≠ 0 := by
  rw [star_dotProduct_star,dotProduct_comm w v]
  simpa using h

lemma three_null (hu : Isotropic u) (hv : Isotropic v) (hw : Isotropic w)
    (huv : u ⬝ᵥ v ≠ 0) (huw : u ⬝ᵥ w ≠ 0) (hvw : v ⬝ᵥ w ≠ 0) :
    (u ⨯₃ v) ⬝ᵥ w ≠ 0 := by
  intro he
  have ht : ((u ⨯₃ v) ⨯₃ w) ⬝ᵥ ((u ⨯₃ v) ⨯₃ w) = 0 := by
    rw [cross_dot_cross,he,hw.2,mul_zero,zero_mul,sub_zero]
  rw [cross_cross_eq_smul_sub_smul] at ht
  simp only [sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    hu.2,hv.2,dotProduct_comm v u] at ht
  apply mul_ne_zero (mul_ne_zero huw hvw) huv
  linear_combination -ht/2

lemma three_orthogonal (hu : Isotropic u) (hv : Isotropic v) (hw : Isotropic w)
    (huv : u ⬝ᵥ v ≠ 0) (huw : u ⬝ᵥ w ≠ 0) (hvw : v ⬝ᵥ w ≠ 0)
    (hqu : q ⬝ᵥ u = 0) (hqv : q ⬝ᵥ v = 0) (hqw : q ⬝ᵥ w = 0) : q = 0 := by
  have hn : (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) ≠ 0 := by
    rw [cross_dot_cross,hu.2,zero_mul,zero_sub,dotProduct_comm v u]
    exact neg_ne_zero.mpr (mul_ne_zero huv huv)
  have he : (u ⨯₃ v) ⨯₃ q = 0 := by
    rw [cross_cross_eq_smul_sub_smul,dotProduct_comm u,dotProduct_comm v,hqu,hqv,zero_smul,
      zero_smul,sub_self]
  obtain ⟨c,rfl⟩ := cross_parallel he hn
  rw [smul_dotProduct,smul_eq_mul] at hqw
  rw [(mul_eq_zero.mp hqw).resolve_right (three_null hu hv hw huv huw hvw),zero_smul]

end Heat.Helmholtz.Invertible
