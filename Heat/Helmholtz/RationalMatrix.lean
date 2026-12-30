module

public import Heat.Helmholtz.RationalLead

@[expose] public section

/-! A single polynomial denominator suffices to recover an unknown tuple from a rectangular full-column-rank system on the whole family. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

variable {R : Type*} [CommRing R] {Ω I : Type*}
  {τ : Ω → R →+* ℝ} {s : I → R} {f g h : R}

variable {J : Type*} [Fintype J] {u : J → R} {x : Ω} {v : J → ℝ} {r t : ℝ}

variable {K : Type*} [Fintype K] [DecidableEq J]

lemma normal_det (M : Matrix K J ℝ) (h : ∀ v, M *ᵥ v = 0 → v = 0) :
    (Mᵀ * M).det ≠ 0 := by
  have ht : LinearMap.ker M.mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun v hv => h v hv
  rw [← Matrix.ker_mulVecLin_transpose_mul_self] at ht
  have hu : Function.Injective (Mᵀ * M).mulVec := LinearMap.ker_eq_bot.mp ht
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hu)).ne_zero

omit [Fintype J] [DecidableEq J] in
lemma map_product {L : Type*} (A : Matrix L K (Poly I)) (B : Matrix K J (Poly I))
    (e : Poly I →+* R) :
    (A*B).map e = A.map e * B.map e := by
  ext i j
  exact e.map_matrix_mul A B i j

lemma rectangular (M : Matrix K J (Poly I))
    (hr : ∀ k, M k ∈ rows τ s u)
    (hi : ∀ x v, M.map (mark τ s x) *ᵥ v = 0 → v = 0) :
    ∀ i, Known τ s (u i) := by
  let N := Mᵀ*M
  let P := N.adjugate * Mᵀ
  have hg : Good τ (applyAt s N.det) := by
    intro x
    change mark τ s x N.det ≠ 0
    rw [RingHom.map_det]
    have he : (mark τ s x).mapMatrix N = (M.map (mark τ s x))ᵀ * M.map (mark τ s x) :=
      map_product Mᵀ M _
    rw [he]
    exact normal_det _ (hi x)
  have hp : P * M = N.det • (1 : Matrix J J (Poly I)) := by
    rw [show P = _ from rfl,Matrix.mul_assoc,N.adjugate_mul]
  have hq : P.map (applyAt s) * M.map (applyAt s) =
      applyAt s N.det • (1 : Matrix J J R) := by
    rw [← map_product,hp]
    ext i j
    simp [Matrix.one_apply,apply_ite (applyAt s)]
  have hk (k : K) : Known τ s ((M.map (applyAt s) *ᵥ u) k) := hr k
  intro i
  have he : Known τ s ((P.map (applyAt s) *ᵥ (M.map (applyAt s) *ᵥ u)) i) :=
    Known.sum (fun k => (Known.poly (P i k)).mul (hk k))
  rw [mulVec_mulVec,hq,Matrix.smul_mulVec,one_mulVec,Pi.smul_apply,smul_eq_mul] at he
  exact (Known.poly N.det).cancel hg he

end Heat.Helmholtz.Rational
