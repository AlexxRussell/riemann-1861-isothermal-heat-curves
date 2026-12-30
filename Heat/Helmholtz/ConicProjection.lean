module

public import Heat.Helmholtz.ConicVector

@[expose] public section

/-! A quadratic form on a real two-plane is scalar exactly when it vanishes on a complex null line. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


open Fiber
variable {u v t x y : Point}

lemma split_orthogonal (hn : Symbol.IsNull u v) (ht : t ≠ 0) (hv : leg u v t = 0)
    (hx : x ⬝ᵥ t = 0) : ∃ a b : ℝ, x = a • u + b • v := by
  obtain ⟨hu,hv⟩ := (leg_zero_iff _ _ _).mp hv
  have hs := frame hn
  have he : t = (t ⬝ᵥ normal u v) • normal u v := by
    simpa [blend,hu,hv] using hs.split t
  have hnz : t ⬝ᵥ normal u v ≠ 0 := by
    intro hz
    exact ht (by simpa [hz] using he)
  have hh : x ⬝ᵥ normal u v = 0 := by
    rw [he,dotProduct_smul,smul_eq_mul] at hx
    exact (mul_eq_zero.mp hx).resolve_left hnz
  refine ⟨(x ⬝ᵥ u)/(u ⬝ᵥ u),(x ⬝ᵥ v)/(u ⬝ᵥ u),?_⟩
  simpa [blend,hh] using hs.split x

lemma orthogonal_ne (hn : Symbol.IsNull u v) (ht : t ≠ 0) (hv : leg u v t = 0)
    (hx : x ⬝ᵥ t = 0) (hne : x ≠ 0) : leg u v x ≠ 0 := by
  intro he
  obtain ⟨ha,hb⟩ := (leg_zero_iff _ _ _).mp he
  obtain ⟨a,b,h⟩ := split_orthogonal hn ht hv hx
  apply (dot_pos hne).ne'
  calc
    x ⬝ᵥ x = x ⬝ᵥ (a • u + b • v) := congrArg (fun z => x ⬝ᵥ z) h
    _ = 0 := by simp [dotProduct_add,dotProduct_smul,ha,hb]

lemma conformal (hn : Symbol.IsNull u v) (ht : t ≠ 0) (hv : leg u v t = 0)
    (L : Point →L[ℝ] Point)
    (he : L u ⬝ᵥ u = L v ⬝ᵥ v) (ho : L u ⬝ᵥ v + L v ⬝ᵥ u = 0) :
    ∃ k : ℝ, ∀ x y : Point, x ⬝ᵥ t = 0 → y ⬝ᵥ t = 0 →
      L x ⬝ᵥ y + L y ⬝ᵥ x = k * (x ⬝ᵥ y) := by
  refine ⟨2 * (L u ⬝ᵥ u)/(u ⬝ᵥ u),?_⟩
  intro x y hx hy
  obtain ⟨a,b,rfl⟩ := split_orthogonal hn ht hv hx
  obtain ⟨c,d,rfl⟩ := split_orthogonal hn ht hv hy
  have hs := frame hn
  have hp := hs.pos.ne'
  simp only [map_add,map_smul,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,hs.xy,hs.yx,← hn.2.1,← he]
  field_simp
  linear_combination (u ⬝ᵥ u) * (a*d+b*c) * ho

end Heat.Helmholtz.Conic
