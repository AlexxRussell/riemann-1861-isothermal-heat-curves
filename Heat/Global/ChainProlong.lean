module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! Universal full-column-rank certificate for the `41 × 30` order-4 prolongation
system of the `m_loc = 2` PDE system `eq:sys-15` (`thm:chain-tree(1)`):
for every nondegenerate state `(N, M, W)` in `ℝ³` with `N ×₃ M ≠ 0` and `W ≠ 0`,
at least one of the eight rational moment-curve directions
`Y_j = (1, j, j²)` (`0 ≤ j ≤ 7`) gives exact column rank `30` (injective
linear map on the 30-dimensional space of order-4 symmetric jet pairs `(f, g)`). -/

noncomputable section
namespace Heat.Global.ChainProlong
open BigOperators Matrix
open scoped Matrix

/-- 3-component real vector. -/
abbrev Vec3 := Fin 3 → ℝ

/-- Degree-`n` multi-index in 3 variables. -/
abbrev Multi (n : ℕ) := {a : Fin 3 → ℕ // a 0 + a 1 + a 2 = n}

instance instFintypeMulti (n : ℕ) : Fintype (Multi n) :=
  Fintype.ofEquiv {a : Fin 3 → Fin (n + 1) // (a 0).1 + (a 1).1 + (a 2).1 = n}
    { toFun := fun a => ⟨fun i => (a.1 i).1, a.2⟩
      invFun := fun a => ⟨fun i => ⟨a.1 i, by have := a.2; fin_cases i <;> dsimp <;> omega⟩, a.2⟩
      left_inv := fun a => by ext i; rfl
      right_inv := fun a => by ext i; rfl }

/-- Standard basis multi-index `e_k` of degree 1. -/
def basisM (k : Fin 3) : Multi 1 :=
  ⟨fun i => if i = k then 1 else 0, by fin_cases k <;> decide⟩

/-- Addition of multi-indices. -/
def addM {m n : ℕ} (a : Multi m) (b : Multi n) : Multi (m + n) :=
  ⟨fun i => a.1 i + b.1 i, by have := a.2; have := b.2; dsimp; omega⟩

/-- One of the eight rational moment-curve directions `Y_j = (1, j, j²)`. -/
def dirVec (j : Fin 8) : Vec3 := ![1, (j.1 : ℝ), ((j.1 : ℝ) ^ 2)]

/-- Dot product on `Vec3`. -/
def dot3 (u v : Vec3) : ℝ := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Cross product on `Vec3`. -/
def cross3 (u v : Vec3) : Vec3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- Convert a 4-tuple of coordinate indices into a degree-4 multi-index. -/
def count4 (i₀ i₁ i₂ i₃ : Fin 3) : Multi 4 :=
  ⟨fun k =>
      (if i₀ = k then 1 else 0) + (if i₁ = k then 1 else 0) +
      (if i₂ = k then 1 else 0) + (if i₃ = k then 1 else 0),
    by fin_cases i₀ <;> fin_cases i₁ <;> fin_cases i₂ <;> fin_cases i₃ <;> decide⟩

/-- Symmetric 4-tensor induced by a degree-4 jet array `f : Multi 4 → ℝ`. -/
def symT (f : Multi 4 → ℝ) (i₀ i₁ i₂ i₃ : Fin 3) : ℝ :=
  f (count4 i₀ i₁ i₂ i₃)

lemma count4_eq_addM (a b c d : Fin 3) :
    count4 a b c d = addM (addM (basisM a) (basisM b)) (addM (basisM c) (basisM d)) := by
  ext k; dsimp [count4, addM, basisM]
  have hf (x : Fin 3) : (if x = k then (1 : ℕ) else 0) = (if k = x then 1 else 0) := by
    by_cases hx : x = k
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  rw [hf a, hf b, hf c, hf d]; omega

private lemma exists_count4 (a : Multi 4) :
    ∃ i₀ i₁ i₂ i₃ : Fin 3, count4 i₀ i₁ i₂ i₃ = a := by
  have ha : a.1 0 + a.1 1 + a.1 2 = 4 := a.2
  have hmk (i₀ i₁ i₂ i₃ : Fin 3)
      (h0 : (count4 i₀ i₁ i₂ i₃).1 0 = a.1 0)
      (h1 : (count4 i₀ i₁ i₂ i₃).1 1 = a.1 1)
      (h2 : (count4 i₀ i₁ i₂ i₃).1 2 = a.1 2) : count4 i₀ i₁ i₂ i₃ = a :=
    Subtype.ext (funext fun k => by fin_cases k; exact h0; exact h1; exact h2)
  have h0_le : a.1 0 ≤ 4 := by omega
  have h1_le : a.1 1 ≤ 4 := by omega
  interval_cases h0 : a.1 0 <;> interval_cases h1 : a.1 1 <;> (try omega)
  · exact ⟨2, 2, 2, 2, hmk _ _ _ _ rfl rfl (by dsimp [count4]; omega)⟩
  · exact ⟨1, 2, 2, 2, hmk _ _ _ _ rfl rfl (by dsimp [count4]; omega)⟩
  · exact ⟨1, 1, 2, 2, hmk _ _ _ _ rfl rfl (by dsimp [count4]; omega)⟩
  · exact ⟨1, 1, 1, 2, hmk _ _ _ _ rfl rfl (by dsimp [count4]; omega)⟩
  · exact ⟨1, 1, 1, 1, hmk _ _ _ _ rfl rfl (by dsimp [count4]; omega)⟩
  · exact ⟨0, 2, 2, 2, hmk _ _ _ _ rfl rfl (by dsimp [count4]; omega)⟩
  · exact ⟨0, 1, 2, 2, hmk _ _ _ _ rfl rfl (by dsimp [count4]; omega)⟩
  · exact ⟨0, 1, 1, 2, hmk _ _ _ _ rfl rfl (by dsimp [count4]; omega)⟩
  · exact ⟨0, 1, 1, 1, hmk _ _ _ _ rfl rfl (by dsimp [count4]; omega)⟩
  · exact ⟨0, 0, 2, 2, hmk _ _ _ _ rfl rfl (by dsimp [count4]; omega)⟩
  · exact ⟨0, 0, 1, 2, hmk _ _ _ _ rfl rfl (by dsimp [count4]; omega)⟩
  · exact ⟨0, 0, 1, 1, hmk _ _ _ _ rfl rfl (by dsimp [count4]; omega)⟩
  · exact ⟨0, 0, 0, 2, hmk _ _ _ _ rfl rfl (by dsimp [count4]; omega)⟩
  · exact ⟨0, 0, 0, 1, hmk _ _ _ _ rfl rfl (by dsimp [count4]; omega)⟩
  · exact ⟨0, 0, 0, 0, hmk _ _ _ _ rfl rfl (by dsimp [count4]; omega)⟩

lemma symT_perm01 (f : Multi 4 → ℝ) (a b c d : Fin 3) :
    symT f a b c d = symT f b a c d := by
  unfold symT; congr 1; ext k; simp [count4]; ring

lemma symT_perm12 (f : Multi 4 → ℝ) (a b c d : Fin 3) :
    symT f a b c d = symT f a c b d := by
  unfold symT; congr 1; ext k; simp [count4]; ring

lemma symT_perm23 (f : Multi 4 → ℝ) (a b c d : Fin 3) :
    symT f a b c d = symT f a b d c := by
  unfold symT; congr 1; ext k; simp [count4]; ring

/-- Order-4 prolongation linear system (`check_09_q9_p2b_chain.py`, `thm:chain-tree(1)`):
maps a pair of degree-4 jet arrays `(f, g)` (`15 + 15 = 30` unknowns) to
`12` Laplacian rows + `9` line-equation rows + `20` directional-derivative rows (`41` equations). -/
def prolongMap (N M W Y : Vec3) (fg : (Multi 4 → ℝ) × (Multi 4 → ℝ)) :
    (Fin 2 × Multi 2 → ℝ) × (Fin 3 × Fin 3 → ℝ) × (Fin 2 × Multi 3 → ℝ) :=
  let T := cross3 N M
  let f := fg.1
  let g := fg.2
  let lap := fun (p : Fin 2 × Multi 2) =>
    let arr := if p.1 = 0 then f else g
    ∑ e : Fin 3, arr (addM p.2 (addM (basisM e) (basisM e)))
  let line := fun (p : Fin 3 × Fin 3) =>
    let a := p.1
    let U : Vec3 := fun e => ∑ j : Fin 3, ∑ k : Fin 3, T j * T k * symT f a e j k
    let V : Vec3 := fun e => ∑ j : Fin 3, ∑ k : Fin 3, T j * T k * symT g a e j k
    let dG : Vec3 := ![2 * dot3 N U, dot3 M U + dot3 N V, 2 * dot3 M V]
    cross3 W dG p.2
  let dir := fun (p : Fin 2 × Multi 3) =>
    let arr := if p.1 = 0 then f else g
    ∑ e : Fin 3, Y e * arr (addM p.2 (basisM e))
  (lap, line, dir)

/-- Exact linearity of `prolongMap`. -/
def prolongLin (N M W Y : Vec3) :
    ((Multi 4 → ℝ) × (Multi 4 → ℝ)) →ₗ[ℝ]
      (Fin 2 × Multi 2 → ℝ) × (Fin 3 × Fin 3 → ℝ) × (Fin 2 × Multi 3 → ℝ) where
  toFun := prolongMap N M W Y
  map_add' x y := by
    rcases x with ⟨fx, gx⟩; rcases y with ⟨fy, gy⟩
    have h1 : ∀ p : Fin 2 × Multi 2,
        (prolongMap N M W Y (fx + fy, gx + gy)).1 p =
          (prolongMap N M W Y (fx, gx)).1 p + (prolongMap N M W Y (fy, gy)).1 p := by
      intro p; dsimp only [prolongMap]; split_ifs <;> simp [Finset.sum_add_distrib]
    have h2 : ∀ p : Fin 3 × Fin 3,
        (prolongMap N M W Y (fx + fy, gx + gy)).2.1 p =
          (prolongMap N M W Y (fx, gx)).2.1 p + (prolongMap N M W Y (fy, gy)).2.1 p := by
      rintro ⟨pa, pb⟩
      set T : Vec3 := cross3 N M
      let Uf (f : Multi 4 → ℝ) : Vec3 := fun e => ∑ j : Fin 3, ∑ k : Fin 3, T j * T k * symT f pa e j k
      have hU (e : Fin 3) : Uf (fx + fy) e = Uf fx e + Uf fy e := by
        dsimp only [Uf, symT]
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have hV (e : Fin 3) : Uf (gx + gy) e = Uf gx e + Uf gy e := by
        dsimp only [Uf, symT]
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
      have hd1 : dot3 N (Uf (fx + fy)) = dot3 N (Uf fx) + dot3 N (Uf fy) := by
        unfold dot3; rw [hU 0, hU 1, hU 2]; ring
      have hd2 : dot3 M (Uf (fx + fy)) = dot3 M (Uf fx) + dot3 M (Uf fy) := by
        unfold dot3; rw [hU 0, hU 1, hU 2]; ring
      have hd3 : dot3 N (Uf (gx + gy)) = dot3 N (Uf gx) + dot3 N (Uf gy) := by
        unfold dot3; rw [hV 0, hV 1, hV 2]; ring
      have hd4 : dot3 M (Uf (gx + gy)) = dot3 M (Uf gx) + dot3 M (Uf gy) := by
        unfold dot3; rw [hV 0, hV 1, hV 2]; ring
      change cross3 W ![2 * dot3 N (Uf (fx + fy)), dot3 M (Uf (fx + fy)) + dot3 N (Uf (gx + gy)),
          2 * dot3 M (Uf (gx + gy))] pb =
        cross3 W ![2 * dot3 N (Uf fx), dot3 M (Uf fx) + dot3 N (Uf gx), 2 * dot3 M (Uf gx)] pb +
        cross3 W ![2 * dot3 N (Uf fy), dot3 M (Uf fy) + dot3 N (Uf gy), 2 * dot3 M (Uf gy)] pb
      fin_cases pb <;> dsimp [cross3] <;> simp only [hd1, hd2, hd3, hd4] <;> ring
    have h3 : ∀ p : Fin 2 × Multi 3,
        (prolongMap N M W Y (fx + fy, gx + gy)).2.2 p =
          (prolongMap N M W Y (fx, gx)).2.2 p + (prolongMap N M W Y (fy, gy)).2.2 p := by
      intro p; dsimp only [prolongMap]; split_ifs <;> simp [mul_add, Finset.sum_add_distrib]
    exact Prod.ext (funext h1) (Prod.ext (funext h2) (funext h3))
  map_smul' c x := by
    rcases x with ⟨fx, gx⟩
    have h1 : ∀ p : Fin 2 × Multi 2,
        (prolongMap N M W Y (c • fx, c • gx)).1 p = c * (prolongMap N M W Y (fx, gx)).1 p := by
      intro p; dsimp only [prolongMap]; split_ifs <;> simp [Finset.mul_sum]
    have h2 : ∀ p : Fin 3 × Fin 3,
        (prolongMap N M W Y (c • fx, c • gx)).2.1 p = c * (prolongMap N M W Y (fx, gx)).2.1 p := by
      rintro ⟨pa, pb⟩
      set T : Vec3 := cross3 N M
      let Uf (f : Multi 4 → ℝ) : Vec3 := fun e => ∑ j : Fin 3, ∑ k : Fin 3, T j * T k * symT f pa e j k
      have hU (e : Fin 3) : Uf (c • fx) e = c * Uf fx e := by
        dsimp only [Uf, symT]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      have hV (e : Fin 3) : Uf (c • gx) e = c * Uf gx e := by
        dsimp only [Uf, symT]
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      have hd1 : dot3 N (Uf (c • fx)) = c * dot3 N (Uf fx) := by
        unfold dot3; rw [hU 0, hU 1, hU 2]; ring
      have hd2 : dot3 M (Uf (c • fx)) = c * dot3 M (Uf fx) := by
        unfold dot3; rw [hU 0, hU 1, hU 2]; ring
      have hd3 : dot3 N (Uf (c • gx)) = c * dot3 N (Uf gx) := by
        unfold dot3; rw [hV 0, hV 1, hV 2]; ring
      have hd4 : dot3 M (Uf (c • gx)) = c * dot3 M (Uf gx) := by
        unfold dot3; rw [hV 0, hV 1, hV 2]; ring
      change cross3 W ![2 * dot3 N (Uf (c • fx)), dot3 M (Uf (c • fx)) + dot3 N (Uf (c • gx)),
          2 * dot3 M (Uf (c • gx))] pb =
        c * cross3 W ![2 * dot3 N (Uf fx), dot3 M (Uf fx) + dot3 N (Uf gx), 2 * dot3 M (Uf gx)] pb
      fin_cases pb <;> dsimp [cross3] <;> simp only [hd1, hd2, hd3, hd4] <;> ring
    have h3 : ∀ p : Fin 2 × Multi 3,
        (prolongMap N M W Y (c • fx, c • gx)).2.2 p = c * (prolongMap N M W Y (fx, gx)).2.2 p := by
      intro p; dsimp only [prolongMap]; split_ifs <;> simp [Finset.mul_sum, mul_left_comm]
    exact Prod.ext (funext h1) (Prod.ext (funext h2) (funext h3))

lemma card_multi2 : Fintype.card (Multi 2) = 6 := by decide
lemma card_multi3 : Fintype.card (Multi 3) = 10 := by decide
lemma card_multi4 : Fintype.card (Multi 4) = 15 := by decide

/-- Exact dimensions: domain has dimension `30`, codomain has dimension `41`. -/
theorem prolong_dims :
    Module.finrank ℝ ((Multi 4 → ℝ) × (Multi 4 → ℝ)) = 30 ∧
    Module.finrank ℝ ((Fin 2 × Multi 2 → ℝ) × (Fin 3 × Fin 3 → ℝ) × (Fin 2 × Multi 3 → ℝ)) = 41 := by
  refine ⟨?_, ?_⟩
  · rw [Module.finrank_prod, Module.finrank_pi, card_multi4]
  · rw [Module.finrank_prod, Module.finrank_prod, Module.finrank_pi, Module.finrank_pi,
      Module.finrank_pi, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      card_multi2, card_multi3]
    norm_num

/-- Canonical linear equivalence from the 30 jet unknowns to `Fin 30 → ℝ`. -/
def domEquiv : ((Multi 4 → ℝ) × (Multi 4 → ℝ)) ≃ₗ[ℝ] (Fin 30 → ℝ) :=
  let eIdx : (Multi 4 ⊕ Multi 4) ≃ Fin 30 :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, card_multi4])
  { toFun := fun p k => Sum.elim p.1 p.2 (eIdx.symm k)
    invFun := fun v => (fun a => v (eIdx (Sum.inl a)), fun a => v (eIdx (Sum.inr a)))
    map_add' := fun p q => by
      funext k
      cases h : eIdx.symm k with
      | inl a => simp [h]
      | inr a => simp [h]
    map_smul' := fun c p => by
      funext k
      cases h : eIdx.symm k with
      | inl a => simp [h]
      | inr a => simp [h]
    left_inv := fun ⟨f, g⟩ => by ext a <;> simp
    right_inv := fun v => by
      funext k
      have hk : eIdx (eIdx.symm k) = k := eIdx.apply_symm_apply k
      cases h : eIdx.symm k with
      | inl a => rw [h] at hk; dsimp only; rw [h]; exact congrArg v hk
      | inr a => rw [h] at hk; dsimp only; rw [h]; exact congrArg v hk }

/-- Explicit index type for the 41 prolongation equations. -/
abbrev CodIdx := (Fin 2 × Multi 2) ⊕ ((Fin 3 × Fin 3) ⊕ (Fin 2 × Multi 3))

lemma card_codIdx : Fintype.card CodIdx = 41 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, card_multi2, card_multi3]

/-- Canonical linear equivalence from the 41 prolongation equations to `Fin 41 → ℝ`. -/
def codEquiv :
    ((Fin 2 × Multi 2 → ℝ) × (Fin 3 × Fin 3 → ℝ) × (Fin 2 × Multi 3 → ℝ)) ≃ₗ[ℝ] (Fin 41 → ℝ) :=
  let eIdx : CodIdx ≃ Fin 41 := Fintype.equivFinOfCardEq card_codIdx
  { toFun := fun p k => Sum.elim p.1 (Sum.elim p.2.1 p.2.2) (eIdx.symm k)
    invFun := fun v =>
      (fun a => v (eIdx (Sum.inl a)),
       fun a => v (eIdx (Sum.inr (Sum.inl a))),
       fun a => v (eIdx (Sum.inr (Sum.inr a))))
    map_add' := fun p q => by
      funext k
      change Sum.elim (p.1 + q.1) (Sum.elim (p.2.1 + q.2.1) (p.2.2 + q.2.2)) (eIdx.symm k) =
        Sum.elim p.1 (Sum.elim p.2.1 p.2.2) (eIdx.symm k) +
          Sum.elim q.1 (Sum.elim q.2.1 q.2.2) (eIdx.symm k)
      cases eIdx.symm k with
      | inl a => rfl
      | inr s => cases s <;> rfl
    map_smul' := fun c p => by
      funext k
      change Sum.elim (c • p.1) (Sum.elim (c • p.2.1) (c • p.2.2)) (eIdx.symm k) =
        c • Sum.elim p.1 (Sum.elim p.2.1 p.2.2) (eIdx.symm k)
      cases eIdx.symm k with
      | inl a => rfl
      | inr s => cases s <;> rfl
    left_inv := fun ⟨a, b, c⟩ => by ext x <;> simp
    right_inv := fun v => by
      funext k
      change Sum.elim (fun a => v (eIdx (Sum.inl a)))
        (Sum.elim (fun a => v (eIdx (Sum.inr (Sum.inl a))))
                  (fun a => v (eIdx (Sum.inr (Sum.inr a))))) (eIdx.symm k) = v k
      have hk : eIdx (eIdx.symm k) = k := eIdx.apply_symm_apply k
      cases h : eIdx.symm k with
      | inl a => rw [h] at hk; simp [hk]
      | inr s => cases s with
        | inl a => rw [h] at hk; simp [hk]
        | inr a => rw [h] at hk; simp [hk] }

/-- Explicit `41 × 30` real matrix representing `prolongLin N M W Y` in canonical bases. -/
def prolongMatrix4 (N M W Y : Vec3) : Matrix (Fin 41) (Fin 30) ℝ :=
  Matrix.of fun r c => (codEquiv (prolongLin N M W Y (domEquiv.symm (Pi.single c 1)))) r

lemma matrix_mulVecLin_eq (N M W Y : Vec3) :
    (prolongMatrix4 N M W Y).mulVecLin =
      codEquiv.toLinearMap.comp ((prolongLin N M W Y).comp domEquiv.symm.toLinearMap) := by
  apply LinearMap.ext; intro v
  funext r
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, prolongMatrix4, Matrix.of_apply,
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  conv_rhs => rw [show v = ∑ c : Fin 30, v c • Pi.single c (1 : ℝ) by
    funext k; simp [Finset.sum_apply, Pi.single_apply]]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  congr 1; ext c; ring

lemma matrix_rank_eq_lin_rank (N M W Y : Vec3) :
    Module.finrank ℝ (LinearMap.range (prolongMatrix4 N M W Y).mulVecLin) =
      Module.finrank ℝ (LinearMap.range (prolongLin N M W Y)) := by
  rw [matrix_mulVecLin_eq, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ domEquiv.symm.range]
  exact LinearEquiv.finrank_map_eq codEquiv _

/-- Construct an orthonormal right-handed frame `(e₀, e₁, e₂)` with `e₂ = Y / |Y|`. -/
private lemma exists_orthonormal_frame {Y : Vec3} (hY : Y ≠ 0) :
    ∃ e : Fin 3 → Vec3,
      (∀ r s : Fin 3, dot3 (e r) (e s) = if r = s then 1 else 0) ∧
      (∀ j k : Fin 3, ∑ r : Fin 3, e r j * e r k = if j = k then 1 else 0) ∧
      (∃ s : ℝ, s > 0 ∧ e 2 = fun j => s * Y j) := by
  have hY2 : 0 < dot3 Y Y := by
    by_contra h
    push Not at h
    have h0 : Y 0 = 0 ∧ Y 1 = 0 ∧ Y 2 = 0 := by
      unfold dot3 at h
      exact ⟨by nlinarith [sq_nonneg (Y 0), sq_nonneg (Y 1), sq_nonneg (Y 2)],
        by nlinarith [sq_nonneg (Y 0), sq_nonneg (Y 1), sq_nonneg (Y 2)],
        by nlinarith [sq_nonneg (Y 0), sq_nonneg (Y 1), sq_nonneg (Y 2)]⟩
    exact hY (funext fun i => by fin_cases i <;> tauto)
  set nY := √(dot3 Y Y)
  have hnY : 0 < nY := Real.sqrt_pos.mpr hY2
  let e2 : Vec3 := fun j => nY⁻¹ * Y j
  have he2_unit : dot3 e2 e2 = 1 := by
    unfold dot3 e2
    have hsq : nY ^ 2 = dot3 Y Y := Real.sq_sqrt hY2.le
    field_simp [hnY.ne']
    unfold dot3 at hsq; linarith
  -- Pick a vector `a` not parallel to `e2` (one of the three coordinate axes).
  have hpick : ∃ a : Vec3, cross3 e2 a ≠ 0 := by
    by_contra h; push Not at h
    have h0 := h ![1, 0, 0]
    have h1 := h ![0, 1, 0]
    have h2 := h ![0, 0, 1]
    have he2_0 : e2 0 = 0 := by
      have := congrFun h1 2; simp [cross3] at this; exact this
    have he2_1 : e2 1 = 0 := by
      have := congrFun h2 0; simp [cross3] at this; exact this
    have he2_2 : e2 2 = 0 := by
      have := congrFun h0 1; simp [cross3] at this; exact this
    unfold dot3 at he2_unit
    rw [he2_0, he2_1, he2_2] at he2_unit; norm_num at he2_unit
  obtain ⟨a, ha⟩ := hpick
  let u := cross3 e2 a
  have hu2 : 0 < dot3 u u := by
    by_contra h; push Not at h
    unfold dot3 at h
    exact ha (funext fun i => by
      fin_cases i <;> dsimp <;>
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)])
  set nu := √(dot3 u u)
  have hnu : 0 < nu := Real.sqrt_pos.mpr hu2
  let e0 : Vec3 := fun j => nu⁻¹ * u j
  let e1 : Vec3 := cross3 e2 e0
  have he0_unit : dot3 e0 e0 = 1 := by
    unfold dot3 e0
    have hsq : nu ^ 2 = dot3 u u := Real.sq_sqrt hu2.le
    field_simp [hnu.ne']
    unfold dot3 at hsq; linarith
  have he20 : dot3 e2 e0 = 0 := by
    unfold dot3 e2 e0 u cross3; dsimp; ring
  have he1_unit : dot3 e1 e1 = 1 := by
    have hlag : dot3 (cross3 e2 e0) (cross3 e2 e0) =
        dot3 e2 e2 * dot3 e0 e0 - (dot3 e2 e0) ^ 2 := by
      unfold dot3 cross3; dsimp; ring
    rw [show e1 = cross3 e2 e0 from rfl, hlag, he2_unit, he0_unit, he20]; norm_num
  have he21 : dot3 e2 e1 = 0 := by unfold dot3 e1 cross3; dsimp; ring
  have he01 : dot3 e0 e1 = 0 := by unfold dot3 e1 cross3; dsimp; ring
  let e : Fin 3 → Vec3 := ![e0, e1, e2]
  have horth : ∀ r s : Fin 3, dot3 (e r) (e s) = if r = s then 1 else 0 := by
    intro r s
    fin_cases r <;> fin_cases s <;>
      simp [e, he0_unit, he1_unit, he2_unit, he01, he20, he21,
        show ∀ x y, dot3 x y = dot3 y x from fun x y => by unfold dot3; ring]
  have hrows : ∀ j k : Fin 3, ∑ r : Fin 3, e r j * e r k = if j = k then 1 else 0 := by
    let Q : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun r j => e r j
    have hQQT : Q * Qᵀ = 1 := by
      ext r s
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Q,
        Matrix.one_apply, Fin.sum_univ_three]
      simpa [dot3] using horth r s
    have hQTQ : Qᵀ * Q = 1 := mul_eq_one_comm.mp hQQT
    intro j k
    have := congrFun (congrFun hQTQ j) k
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Q,
      Matrix.one_apply] using this
  exact ⟨e, horth, hrows, nY⁻¹, inv_pos.mpr hnY, rfl⟩

/-- Kernel triviality for a single good direction `Y`. -/
private lemma kernel_trivial_of_good {N M W Y : Vec3}
    (hY : Y ≠ 0) (hTY : dot3 (cross3 N M) Y ≠ 0)
    (hTpar : cross3 (cross3 N M) Y ≠ 0)
    (hWG : cross3 W
      ![dot3 (cross3 N Y) (cross3 N Y),
        dot3 (cross3 N Y) (cross3 M Y),
        dot3 (cross3 M Y) (cross3 M Y)] ≠ 0) :
    ∀ fg, prolongLin N M W Y fg = 0 → fg = 0 := by
  intro ⟨f, g⟩ hzero
  have hz1 : (prolongMap N M W Y (f, g)).1 = 0 := congrArg Prod.fst hzero
  have hz2 : (prolongMap N M W Y (f, g)).2.1 = 0 := congrArg (fun x => x.2.1) hzero
  have hz3 : (prolongMap N M W Y (f, g)).2.2 = 0 := congrArg (fun x => x.2.2) hzero
  have hlap_f : ∀ a : Multi 2, ∑ e : Fin 3, f (addM a (addM (basisM e) (basisM e))) = 0 := by
    intro a; exact congrFun hz1 (0, a)
  have hlap_g : ∀ a : Multi 2, ∑ e : Fin 3, g (addM a (addM (basisM e) (basisM e))) = 0 := by
    intro a; exact congrFun hz1 (1, a)
  have hline : ∀ a e : Fin 3,
      let T := cross3 N M
      let U : Vec3 := fun k => ∑ j : Fin 3, ∑ l : Fin 3, T j * T l * symT f a k j l
      let V : Vec3 := fun k => ∑ j : Fin 3, ∑ l : Fin 3, T j * T l * symT g a k j l
      cross3 W ![2 * dot3 N U, dot3 M U + dot3 N V, 2 * dot3 M V] e = 0 := by
    intro a e; exact congrFun hz2 (a, e)
  have hdir_f : ∀ a : Multi 3, ∑ e : Fin 3, Y e * f (addM a (basisM e)) = 0 := by
    intro a; exact congrFun hz3 (0, a)
  have hdir_g : ∀ a : Multi 3, ∑ e : Fin 3, Y e * g (addM a (basisM e)) = 0 := by
    intro a; exact congrFun hz3 (1, a)
  obtain ⟨e, horth, hrows, sY, hsY_pos, he2⟩ := exists_orthonormal_frame hY
  -- Rotate a symmetric 4-tensor into the orthonormal frame `e`.
  let rot (h : Multi 4 → ℝ) (i₀ i₁ i₂ i₃ : Fin 3) : ℝ :=
    ∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ∑ j₃ : Fin 3,
      e i₀ j₀ * e i₁ j₁ * e i₂ j₂ * e i₃ j₃ * symT h j₀ j₁ j₂ j₃
  have hrot_inv (h : Multi 4 → ℝ) (k₀ k₁ k₂ k₃ : Fin 3) :
      symT h k₀ k₁ k₂ k₃ =
        ∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
          e i₀ k₀ * e i₁ k₁ * e i₂ k₂ * e i₃ k₃ * rot h i₀ i₁ i₂ i₃ := by
    have h1 (F : Fin 3 → ℝ) (k : Fin 3) :
        ∑ i : Fin 3, e i k * ∑ j : Fin 3, e i j * F j = F k := by
      calc ∑ i : Fin 3, e i k * ∑ j : Fin 3, e i j * F j
          = ∑ j : Fin 3, (∑ i : Fin 3, e i k * e i j) * F j := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
        _ = ∑ j : Fin 3, (if k = j then 1 else 0) * F j := by simp_rw [hrows]
        _ = F k := by simp
    have hswap3 (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
        ∑ i : Fin 3, ∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, F i j₀ j₁ j₂ =
          ∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ∑ i : Fin 3, F i j₀ j₁ j₂ := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₀ _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm
    have hswap2 (F : Fin 3 → Fin 3 → Fin 3 → ℝ) :
        ∑ i : Fin 3, ∑ j₀ : Fin 3, ∑ j₁ : Fin 3, F i j₀ j₁ =
          ∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ i : Fin 3, F i j₀ j₁ := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j₀ _ => Finset.sum_comm
    have hpeel3 (i₀ i₁ i₂ : Fin 3) :
        ∑ i₃ : Fin 3, e i₃ k₃ *
            (∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ∑ j₃ : Fin 3,
              e i₀ j₀ * e i₁ j₁ * e i₂ j₂ * e i₃ j₃ * symT h j₀ j₁ j₂ j₃) =
          ∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
            e i₀ j₀ * e i₁ j₁ * e i₂ j₂ * symT h j₀ j₁ j₂ k₃ := by
      simp_rw [Finset.mul_sum]; rw [hswap3]
      refine Finset.sum_congr rfl fun j₀ _ =>
        Finset.sum_congr rfl fun j₁ _ =>
        Finset.sum_congr rfl fun j₂ _ => ?_
      calc ∑ i₃ : Fin 3, ∑ j₃ : Fin 3,
              e i₃ k₃ * (e i₀ j₀ * e i₁ j₁ * e i₂ j₂ * e i₃ j₃ * symT h j₀ j₁ j₂ j₃)
          = (e i₀ j₀ * e i₁ j₁ * e i₂ j₂) *
              ∑ i₃ : Fin 3, e i₃ k₃ * ∑ j₃ : Fin 3, e i₃ j₃ * symT h j₀ j₁ j₂ j₃ := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i₃ _ =>
              Finset.sum_congr rfl fun j₃ _ => by ring
        _ = e i₀ j₀ * e i₁ j₁ * e i₂ j₂ * symT h j₀ j₁ j₂ k₃ := by
            rw [h1 (fun j₃ => symT h j₀ j₁ j₂ j₃) k₃]
    have hpeel2 (i₀ i₁ : Fin 3) :
        ∑ i₂ : Fin 3, e i₂ k₂ *
            (∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
              e i₀ j₀ * e i₁ j₁ * e i₂ j₂ * symT h j₀ j₁ j₂ k₃) =
          ∑ j₀ : Fin 3, ∑ j₁ : Fin 3, e i₀ j₀ * e i₁ j₁ * symT h j₀ j₁ k₂ k₃ := by
      simp_rw [Finset.mul_sum]; rw [hswap2]
      refine Finset.sum_congr rfl fun j₀ _ =>
        Finset.sum_congr rfl fun j₁ _ => ?_
      calc ∑ i₂ : Fin 3, ∑ j₂ : Fin 3,
              e i₂ k₂ * (e i₀ j₀ * e i₁ j₁ * e i₂ j₂ * symT h j₀ j₁ j₂ k₃)
          = (e i₀ j₀ * e i₁ j₁) *
              ∑ i₂ : Fin 3, e i₂ k₂ * ∑ j₂ : Fin 3, e i₂ j₂ * symT h j₀ j₁ j₂ k₃ := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i₂ _ =>
              Finset.sum_congr rfl fun j₂ _ => by ring
        _ = e i₀ j₀ * e i₁ j₁ * symT h j₀ j₁ k₂ k₃ := by
            rw [h1 (fun j₂ => symT h j₀ j₁ j₂ k₃) k₂]
    have hpeel1 (i₀ : Fin 3) :
        ∑ i₁ : Fin 3, e i₁ k₁ *
            (∑ j₀ : Fin 3, ∑ j₁ : Fin 3, e i₀ j₀ * e i₁ j₁ * symT h j₀ j₁ k₂ k₃) =
          ∑ j₀ : Fin 3, e i₀ j₀ * symT h j₀ k₁ k₂ k₃ := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₀ _ => ?_
      calc ∑ i₁ : Fin 3, ∑ j₁ : Fin 3,
              e i₁ k₁ * (e i₀ j₀ * e i₁ j₁ * symT h j₀ j₁ k₂ k₃)
          = e i₀ j₀ * ∑ i₁ : Fin 3, e i₁ k₁ * ∑ j₁ : Fin 3, e i₁ j₁ * symT h j₀ j₁ k₂ k₃ := by
            simp_rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i₁ _ =>
              Finset.sum_congr rfl fun j₁ _ => by ring
        _ = e i₀ j₀ * symT h j₀ k₁ k₂ k₃ := by
            rw [h1 (fun j₁ => symT h j₀ j₁ k₂ k₃) k₁]
    symm
    dsimp only [rot]
    have s3 (i₀ i₁ i₂ : Fin 3) :
        ∑ i₃ : Fin 3, e i₀ k₀ * e i₁ k₁ * e i₂ k₂ * e i₃ k₃ *
            (∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ∑ j₃ : Fin 3,
              e i₀ j₀ * e i₁ j₁ * e i₂ j₂ * e i₃ j₃ * symT h j₀ j₁ j₂ j₃) =
          e i₀ k₀ * e i₁ k₁ * e i₂ k₂ *
            ∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
              e i₀ j₀ * e i₁ j₁ * e i₂ j₂ * symT h j₀ j₁ j₂ k₃ := by
      rw [← hpeel3 i₀ i₁ i₂, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i₃ _ => by ring
    simp_rw [s3]
    have s2 (i₀ i₁ : Fin 3) :
        ∑ i₂ : Fin 3, e i₀ k₀ * e i₁ k₁ * e i₂ k₂ *
            (∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3,
              e i₀ j₀ * e i₁ j₁ * e i₂ j₂ * symT h j₀ j₁ j₂ k₃) =
          e i₀ k₀ * e i₁ k₁ *
            ∑ j₀ : Fin 3, ∑ j₁ : Fin 3, e i₀ j₀ * e i₁ j₁ * symT h j₀ j₁ k₂ k₃ := by
      rw [← hpeel2 i₀ i₁, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i₂ _ => by ring
    simp_rw [s2]
    have s1 (i₀ : Fin 3) :
        ∑ i₁ : Fin 3, e i₀ k₀ * e i₁ k₁ *
            (∑ j₀ : Fin 3, ∑ j₁ : Fin 3, e i₀ j₀ * e i₁ j₁ * symT h j₀ j₁ k₂ k₃) =
          e i₀ k₀ * ∑ j₀ : Fin 3, e i₀ j₀ * symT h j₀ k₁ k₂ k₃ := by
      rw [← hpeel1 i₀, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i₁ _ => by ring
    simp_rw [s1]
    exact h1 (fun j₀ => symT h j₀ k₁ k₂ k₃) k₀
  -- Any kernel component `h` is determined by a single complex number `α`.
  have hbinary (h : Multi 4 → ℝ)
      (hlap : ∀ a : Multi 2, ∑ k : Fin 3, h (addM a (addM (basisM k) (basisM k))) = 0)
      (hdir : ∀ a : Multi 3, ∑ k : Fin 3, Y k * h (addM a (basisM k)) = 0) :
      ∃ α : ℂ, ∀ i₀ i₁ i₂ i₃ : Fin 3,
        rot h i₀ i₁ i₂ i₃ =
          if i₀ ≠ 2 ∧ i₁ ≠ 2 ∧ i₂ ≠ 2 ∧ i₃ ≠ 2 then
            (α * Complex.I ^ (i₀.1 + i₁.1 + i₂.1 + i₃.1)).re
          else 0 := by
    have hrot_sym23 (i₀ i₁ i₂ i₃ : Fin 3) :
        rot h i₀ i₁ i₂ i₃ = rot h i₀ i₁ i₃ i₂ := by
      dsimp only [rot]
      conv_lhs =>
        arg 2; ext j₀; arg 2; ext j₁
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₀ _ =>
        Finset.sum_congr rfl fun j₁ _ =>
        Finset.sum_congr rfl fun j₂ _ =>
        Finset.sum_congr rfl fun j₃ _ => ?_
      rw [symT_perm23]; ring
    have hrot_sym12 (i₀ i₁ i₂ i₃ : Fin 3) :
        rot h i₀ i₁ i₂ i₃ = rot h i₀ i₂ i₁ i₃ := by
      dsimp only [rot]
      conv_lhs =>
        arg 2; ext j₀; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₀ _ =>
        Finset.sum_congr rfl fun j₁ _ =>
        Finset.sum_congr rfl fun j₂ _ =>
        Finset.sum_congr rfl fun j₃ _ => ?_
      rw [symT_perm12]; ring
    have hrot_sym01 (i₀ i₁ i₂ i₃ : Fin 3) :
        rot h i₀ i₁ i₂ i₃ = rot h i₁ i₀ i₂ i₃ := by
      dsimp only [rot]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₀ _ =>
        Finset.sum_congr rfl fun j₁ _ =>
        Finset.sum_congr rfl fun j₂ _ =>
        Finset.sum_congr rfl fun j₃ _ => ?_
      rw [symT_perm01]; ring
    have hvan3 (i₀ i₁ i₂ : Fin 3) : rot h i₀ i₁ i₂ 2 = 0 := by
      dsimp only [rot]
      have hterm (j₀ j₁ j₂ : Fin 3) :
          ∑ j₃ : Fin 3, e i₀ j₀ * e i₁ j₁ * e i₂ j₂ * e 2 j₃ * symT h j₀ j₁ j₂ j₃ = 0 := by
        calc ∑ j₃ : Fin 3, e i₀ j₀ * e i₁ j₁ * e i₂ j₂ * e 2 j₃ * symT h j₀ j₁ j₂ j₃
            = (e i₀ j₀ * e i₁ j₁ * e i₂ j₂ * sY) *
                ∑ j₃ : Fin 3, Y j₃ * h (addM (addM (addM (basisM j₀) (basisM j₁)) (basisM j₂))
                  (basisM j₃)) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₃ _ => ?_
              rw [he2]; dsimp [symT]; rw [count4_eq_addM]
              have hidx : addM (addM (basisM j₀) (basisM j₁)) (addM (basisM j₂) (basisM j₃)) =
                  addM (addM (addM (basisM j₀) (basisM j₁)) (basisM j₂)) (basisM j₃) := by
                ext k; simp [addM]; ring
              rw [hidx]; ring
          _ = 0 := by rw [hdir]; ring
      simp_rw [hterm, Finset.sum_const_zero]
    have hvan (i₀ i₁ i₂ i₃ : Fin 3) (hb : ¬ (i₀ ≠ 2 ∧ i₁ ≠ 2 ∧ i₂ ≠ 2 ∧ i₃ ≠ 2)) :
        rot h i₀ i₁ i₂ i₃ = 0 := by
      by_cases h3 : i₃ = 2
      · rw [h3]; exact hvan3 _ _ _
      by_cases h2 : i₂ = 2
      · rw [hrot_sym23, h2]; exact hvan3 _ _ _
      by_cases h1 : i₁ = 2
      · rw [hrot_sym12, hrot_sym23, h1]; exact hvan3 _ _ _
      have h0 : i₀ = 2 := by tauto
      rw [hrot_sym01, hrot_sym12, hrot_sym23, h0]; exact hvan3 _ _ _
    have htrace (i₀ i₁ : Fin 3) : ∑ r : Fin 3, rot h i₀ i₁ r r = 0 := by
      dsimp only [rot]
      have hswap :
          ∑ r : Fin 3, ∑ j₀ : Fin 3, ∑ j₁ : Fin 3, ∑ j₂ : Fin 3, ∑ j₃ : Fin 3,
            e i₀ j₀ * e i₁ j₁ * e r j₂ * e r j₃ * symT h j₀ j₁ j₂ j₃ =
          ∑ j₀ : Fin 3, ∑ j₁ : Fin 3,
            e i₀ j₀ * e i₁ j₁ *
              ∑ j₂ : Fin 3, ∑ j₃ : Fin 3, (∑ r : Fin 3, e r j₂ * e r j₃) * symT h j₀ j₁ j₂ j₃ := by
        simp only [Finset.mul_sum]
        conv_lhs =>
          rw [Finset.sum_comm]
          arg 2; ext j₀; rw [Finset.sum_comm]
          arg 2; ext j₁; rw [Finset.sum_comm]
          arg 2; ext j₂; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j₀ _ =>
          Finset.sum_congr rfl fun j₁ _ =>
          Finset.sum_congr rfl fun j₂ _ =>
          Finset.sum_congr rfl fun j₃ _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      rw [hswap]
      have hinner (j₀ j₁ : Fin 3) :
          ∑ j₂ : Fin 3, ∑ j₃ : Fin 3, (∑ r : Fin 3, e r j₂ * e r j₃) * symT h j₀ j₁ j₂ j₃ = 0 := by
        simp_rw [hrows, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]
        have heq : (∑ j₂ : Fin 3, symT h j₀ j₁ j₂ j₂) =
            ∑ k : Fin 3, h (addM (addM (basisM j₀) (basisM j₁)) (addM (basisM k) (basisM k))) := by
          refine Finset.sum_congr rfl fun k _ => by dsimp [symT]; rw [count4_eq_addM]
        rw [heq]; exact hlap _
      simp_rw [hinner, mul_zero, Finset.sum_const_zero]
    have htr_bin (i₀ i₁ : Fin 3) : rot h i₀ i₁ 0 0 + rot h i₀ i₁ 1 1 = 0 := by
      have ht := htrace i₀ i₁
      rw [Fin.sum_univ_three, hvan i₀ i₁ 2 2 (by simp)] at ht; linarith
    let c0 := rot h 0 0 0 0
    let c1 := rot h 0 0 0 1
    let α : ℂ := ⟨c0, -c1⟩
    have hc2 : rot h 0 0 1 1 = -c0 := by linarith [htr_bin 0 0]
    have hc3 : rot h 0 1 1 1 = -c1 := by
      have ht := htr_bin 0 1
      have hsym : rot h 0 1 0 0 = c1 := by
        calc rot h 0 1 0 0 = rot h 0 0 1 0 := hrot_sym12 0 1 0 0
          _ = rot h 0 0 0 1 := hrot_sym23 0 0 1 0
      linarith
    have hc4 : rot h 1 1 1 1 = c0 := by
      have ht := htr_bin 1 1
      have hsym : rot h 1 1 0 0 = rot h 0 0 1 1 := by
        calc rot h 1 1 0 0 = rot h 1 0 1 0 := hrot_sym12 1 1 0 0
          _ = rot h 0 1 1 0 := hrot_sym01 1 0 1 0
          _ = rot h 0 1 0 1 := hrot_sym23 0 1 1 0
          _ = rot h 0 0 1 1 := hrot_sym12 0 1 0 1
      linarith
    refine ⟨α, fun i₀ i₁ i₂ i₃ => ?_⟩
    by_cases hb : i₀ ≠ 2 ∧ i₁ ≠ 2 ∧ i₂ ≠ 2 ∧ i₃ ≠ 2
    · rw [ite_eq_left hb]
      -- Reduce any binary 4-tuple by symmetry to one of the 5 counts.
      have hi0 : i₀ = 0 ∨ i₀ = 1 := by
        fin_cases i₀
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hb.1 rfl).elim
      have hi1 : i₁ = 0 ∨ i₁ = 1 := by
        fin_cases i₁
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hb.2.1 rfl).elim
      have hi2 : i₂ = 0 ∨ i₂ = 1 := by
        fin_cases i₂
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hb.2.2.1 rfl).elim
      have hi3 : i₃ = 0 ∨ i₃ = 1 := by
        fin_cases i₃
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact (hb.2.2.2 rfl).elim
      have hr0 : (α * Complex.I ^ 0).re = c0 := by
        rw [pow_zero, mul_one]
      have hr1 : (α * Complex.I ^ 1).re = c1 := by
        rw [pow_one]; simp only [α, Complex.mul_re, Complex.I_re, Complex.I_im]; ring
      have hr2 : (α * Complex.I ^ 2).re = -c0 := by
        rw [Complex.I_sq]; simp only [α, Complex.mul_re, Complex.neg_re, Complex.one_re,
          Complex.neg_im, Complex.one_im]; ring
      have hr3 : (α * Complex.I ^ 3).re = -c1 := by
        rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Complex.I_sq,
          show (-1 : ℂ) * Complex.I = -Complex.I by ring,
          Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
        change c0 * -0 - -c1 * -1 = -c1; ring
      have hr4 : (α * Complex.I ^ 4).re = c0 := by
        rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq,
          show (-1 : ℂ) * (-1) = 1 by ring, mul_one]
      rcases hi0 with rfl | rfl <;> rcases hi1 with rfl | rfl <;>
        rcases hi2 with rfl | rfl <;> rcases hi3 with rfl | rfl
      · exact hr0.symm
      · exact hr1.symm
      · rw [hrot_sym23]; exact hr1.symm
      · rw [hc2]; exact hr2.symm
      · rw [hrot_sym12, hrot_sym23]; exact hr1.symm
      · rw [hrot_sym12, hc2]; exact hr2.symm
      · rw [hrot_sym23, hrot_sym12, hc2]; exact hr2.symm
      · rw [hc3]; exact hr3.symm
      · rw [hrot_sym01, hrot_sym12, hrot_sym23]; exact hr1.symm
      · rw [hrot_sym01, hrot_sym12, hc2]; exact hr2.symm
      · rw [hrot_sym23, hrot_sym01, hrot_sym12, hc2]; exact hr2.symm
      · rw [hrot_sym01, hc3]; exact hr3.symm
      · rw [hrot_sym12, hrot_sym23, hrot_sym01, hrot_sym12, hc2]; exact hr2.symm
      · rw [hrot_sym12, hrot_sym01, hc3]; exact hr3.symm
      · rw [hrot_sym23, hrot_sym12, hrot_sym01, hc3]; exact hr3.symm
      · rw [hc4]; exact hr4.symm
    · rw [ite_eq_right hb]; exact hvan _ _ _ _ hb
  obtain ⟨α, hα⟩ := hbinary f hlap_f hdir_f
  obtain ⟨β, hβ⟩ := hbinary g hlap_g hdir_g
  set T := cross3 N M
  let n : ℂ := ⟨dot3 N (e 0), dot3 N (e 1)⟩
  let m : ℂ := ⟨dot3 M (e 0), dot3 M (e 1)⟩
  let τ : ℂ := ⟨dot3 T (e 0), dot3 T (e 1)⟩
  -- Compute the rotated line-equation vector for `s ∈ {0, 1}`.
  have hcontract (h : Multi 4 → ℝ) (γ : ℂ)
      (hγ : ∀ i₀ i₁ i₂ i₃ : Fin 3, rot h i₀ i₁ i₂ i₃ =
        if i₀ ≠ 2 ∧ i₁ ≠ 2 ∧ i₂ ≠ 2 ∧ i₃ ≠ 2 then
          (γ * Complex.I ^ (i₀.1 + i₁.1 + i₂.1 + i₃.1)).re
        else 0)
      (P : Vec3) (pC : ℂ) (hpC : pC = ⟨dot3 P (e 0), dot3 P (e 1)⟩)
      (s : Fin 2) :
      ∑ a : Fin 3, e s.castSucc a *
        dot3 P (fun k => ∑ j : Fin 3, ∑ l : Fin 3, T j * T l * symT h a k j l) =
      (pC * γ * τ ^ 2 * Complex.I ^ s.1).re := by
    have hexpand :
        ∑ a : Fin 3, e s.castSucc a *
          dot3 P (fun k => ∑ j : Fin 3, ∑ l : Fin 3, T j * T l * symT h a k j l) =
        ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
          dot3 P (e i₁) * dot3 T (e i₂) * dot3 T (e i₃) * rot h s.castSucc i₁ i₂ i₃ := by
      have hterm :
          ∑ a : Fin 3, e s.castSucc a *
            ∑ k : Fin 3, P k * ∑ j : Fin 3, ∑ l : Fin 3, T j * T l * symT h a k j l =
          ∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
            (∑ a : Fin 3, e s.castSucc a * e i₀ a) *
            dot3 P (e i₁) * dot3 T (e i₂) * dot3 T (e i₃) * rot h i₀ i₁ i₂ i₃ := by
        have hswap_a (F : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) :
            ∑ a : Fin 3, ∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3, F a i₀ i₁ i₂ i₃ =
            ∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3, ∑ a : Fin 3, F a i₀ i₁ i₂ i₃ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₀ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₂ _ => Finset.sum_comm
        have hinner_l (a k j : Fin 3) :
            ∑ l : Fin 3, T l * symT h a k j l =
              ∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
                e i₀ a * e i₁ k * e i₂ j * (dot3 T (e i₃) * rot h i₀ i₁ i₂ i₃) := by
          simp_rw [hrot_inv h]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₀ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₃ _ => ?_
          unfold dot3; rw [Fin.sum_univ_three]; ring
        have hinner_j (a k : Fin 3) :
            ∑ j : Fin 3, ∑ l : Fin 3, T j * T l * symT h a k j l =
              ∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
                e i₀ a * e i₁ k * (dot3 T (e i₂) * dot3 T (e i₃) * rot h i₀ i₁ i₂ i₃) := by
          have hr (j : Fin 3) :
              ∑ l : Fin 3, T j * T l * symT h a k j l = T j * ∑ l : Fin 3, T l * symT h a k j l := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
          simp_rw [hr, hinner_l, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₀ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₃ _ => ?_
          unfold dot3; rw [Fin.sum_univ_three]; ring
        have hinner_k (a : Fin 3) :
            ∑ k : Fin 3, P k * ∑ j : Fin 3, ∑ l : Fin 3, T j * T l * symT h a k j l =
              ∑ i₀ : Fin 3, ∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
                e i₀ a * (dot3 P (e i₁) * dot3 T (e i₂) * dot3 T (e i₃) * rot h i₀ i₁ i₂ i₃) := by
          simp_rw [hinner_j, Finset.mul_sum]
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₀ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₂ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i₃ _ => ?_
          unfold dot3; rw [Fin.sum_univ_three]; ring
        simp_rw [hinner_k, Finset.mul_sum]
        rw [hswap_a]
        refine Finset.sum_congr rfl fun i₀ _ =>
          Finset.sum_congr rfl fun i₁ _ =>
          Finset.sum_congr rfl fun i₂ _ =>
          Finset.sum_congr rfl fun i₃ _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ => by ring
      have hdelta : ∀ i₀ : Fin 3, ∑ a : Fin 3, e s.castSucc a * e i₀ a =
          if s.castSucc = i₀ then 1 else 0 := fun i₀ => by
        rw [Fin.sum_univ_three]
        exact horth s.castSucc i₀
      have hdot :
          ∑ a : Fin 3, e s.castSucc a *
            dot3 P (fun k => ∑ j : Fin 3, ∑ l : Fin 3, T j * T l * symT h a k j l) =
          ∑ a : Fin 3, e s.castSucc a *
            ∑ k : Fin 3, P k * ∑ j : Fin 3, ∑ l : Fin 3, T j * T l * symT h a k j l := by
        refine Finset.sum_congr rfl fun a _ => ?_
        congr 1; unfold dot3; rw [Fin.sum_univ_three]
      rw [hdot, hterm]
      simp_rw [hdelta, ite_mul, one_mul, zero_mul]
      simp
    rw [hexpand]
    simp_rw [hγ]
    have hs01 : s = 0 ∨ s = 1 := by fin_cases s; exact Or.inl rfl; exact Or.inr rfl
    have hbin :
        (∑ i₁ : Fin 3, ∑ i₂ : Fin 3, ∑ i₃ : Fin 3,
          dot3 P (e i₁) * dot3 T (e i₂) * dot3 T (e i₃) *
            if s.castSucc ≠ 2 ∧ i₁ ≠ 2 ∧ i₂ ≠ 2 ∧ i₃ ≠ 2 then
              (γ * Complex.I ^ (s.castSucc.1 + i₁.1 + i₂.1 + i₃.1)).re
            else 0) =
        ∑ i₁ : Fin 2, ∑ i₂ : Fin 2, ∑ i₃ : Fin 2,
          dot3 P (e i₁.castSucc) * dot3 T (e i₂.castSucc) * dot3 T (e i₃.castSucc) *
            (γ * Complex.I ^ (s.1 + i₁.1 + i₂.1 + i₃.1)).re := by
      rcases hs01 with rfl | rfl <;>
        simp only [Fin.sum_univ_three, Fin.sum_univ_two, Fin.castSucc_zero, Fin.castSucc_one,
          Fin.val_zero, Fin.val_one, ne_eq, not_true_eq_false, not_false_eq_true,
          show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
          true_and, and_false, false_and, ↓reduceIte, mul_zero, add_zero]
    have hI3r : (Complex.I ^ 3).re = 0 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Complex.I_sq]; simp
    have hI3i : (Complex.I ^ 3).im = -1 := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, pow_add, pow_one, Complex.I_sq]; simp
    have hI4r : (Complex.I ^ 4).re = 1 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; simp
    have hI4i : (Complex.I ^ 4).im = 0 := by
      rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, Complex.I_sq]; simp
    rw [hbin, hpC]
    rcases hs01 with rfl | rfl <;>
      simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.castSucc_zero, Fin.castSucc_one,
        show (0 : ℕ) + 0 + 0 + 0 = 0 from rfl, show (0 : ℕ) + 0 + 0 + 1 = 1 from rfl,
        show (0 : ℕ) + 0 + 1 + 1 = 2 from rfl,
        show (0 : ℕ) + 1 + 1 + 1 = 3 from rfl,
        show (1 : ℕ) + 1 + 1 + 1 = 4 from rfl,
        pow_zero, pow_one, sq,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im,
        hI3r, hI3i, hI4r, hI4i,
        τ] <;> ring
  set c : ℂ := α * τ ^ 2
  set d : ℂ := β * τ ^ 2
  set p : ℂ := n * c
  set q : ℂ := m * d
  set r : ℂ := m * c + n * d
  have hcross_re_im (s : Fin 2) :
      (W 1 * (2 * q * Complex.I ^ s.1).re - W 2 * (r * Complex.I ^ s.1).re = 0) ∧
      (W 2 * (2 * p * Complex.I ^ s.1).re - W 0 * (2 * q * Complex.I ^ s.1).re = 0) ∧
      (W 0 * (r * Complex.I ^ s.1).re - W 1 * (2 * p * Complex.I ^ s.1).re = 0) := by
    have hcomb (k : Fin 3) :
        ∑ a : Fin 3, e s.castSucc a *
          cross3 W
            ![2 * dot3 N (fun idx => ∑ j : Fin 3, ∑ l : Fin 3, T j * T l * symT f a idx j l),
              dot3 M (fun idx => ∑ j : Fin 3, ∑ l : Fin 3, T j * T l * symT f a idx j l) +
                dot3 N (fun idx => ∑ j : Fin 3, ∑ l : Fin 3, T j * T l * symT g a idx j l),
              2 * dot3 M (fun idx => ∑ j : Fin 3, ∑ l : Fin 3, T j * T l * symT g a idx j l)]
            k = 0 := by
      simp_rw [hline, mul_zero, Finset.sum_const_zero]
    have hNF := hcontract f α hα N n rfl s
    have hMF := hcontract f α hα M m rfl s
    have hNG := hcontract g β hβ N n rfl s
    have hMG := hcontract g β hβ M m rfl s
    have hc0 := hcomb 0
    have hc1 := hcomb 1
    have hc2 := hcomb 2
    simp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_sub, Finset.sum_sub_distrib,
      mul_add, Finset.sum_add_distrib] at hc0 hc1 hc2
    have hmul_s (x : ℝ) (fn : Fin 3 → ℝ) :
        ∑ a : Fin 3, e s.castSucc a * (x * fn a) = x * ∑ a : Fin 3, e s.castSucc a * fn a := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    refine ⟨?_, ?_, ?_⟩
    · simp_rw [hmul_s, hMF, hMG, hNG] at hc0
      have h1 : (2 * q * Complex.I ^ s.1).re = 2 * (m * β * τ ^ 2 * Complex.I ^ s.1).re := by
        simp [q, d, mul_assoc]
      have h2 : (r * Complex.I ^ s.1).re =
          (m * α * τ ^ 2 * Complex.I ^ s.1).re + (n * β * τ ^ 2 * Complex.I ^ s.1).re := by
        simp [r, c, d, add_mul, mul_assoc]
      rw [h1, h2]; linarith
    · simp_rw [hmul_s, hNF, hMG] at hc1
      have h1 : (2 * p * Complex.I ^ s.1).re = 2 * (n * α * τ ^ 2 * Complex.I ^ s.1).re := by
        simp [p, c, mul_assoc]
      have h2 : (2 * q * Complex.I ^ s.1).re = 2 * (m * β * τ ^ 2 * Complex.I ^ s.1).re := by
        simp [q, d, mul_assoc]
      rw [h1, h2]; linarith
    · simp_rw [hmul_s, hMF, hNG, hNF] at hc2
      have h1 : (2 * p * Complex.I ^ s.1).re = 2 * (n * α * τ ^ 2 * Complex.I ^ s.1).re := by
        simp [p, c, mul_assoc]
      have h2 : (r * Complex.I ^ s.1).re =
          (m * α * τ ^ 2 * Complex.I ^ s.1).re + (n * β * τ ^ 2 * Complex.I ^ s.1).re := by
        simp [r, c, d, add_mul, mul_assoc]
      rw [h1, h2]; linarith
  have hmkC (u v : ℂ) (h0 : u.re - v.re = 0) (h1 : (u * Complex.I).re - (v * Complex.I).re = 0) :
      u = v := by
    apply Complex.ext
    · linarith
    · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_sub] at h1
      linarith
  have hC0 : (W 1 : ℂ) * (2 * q) = (W 2 : ℂ) * r :=
    hmkC _ _ (by simpa using (hcross_re_im 0).1) (by simpa [mul_assoc] using (hcross_re_im 1).1)
  have hC1 : (W 2 : ℂ) * (2 * p) = (W 0 : ℂ) * (2 * q) :=
    hmkC _ _ (by simpa using (hcross_re_im 0).2.1) (by simpa [mul_assoc] using (hcross_re_im 1).2.1)
  have hC2 : (W 0 : ℂ) * r = (W 1 : ℂ) * (2 * p) :=
    hmkC _ _ (by simpa using (hcross_re_im 0).2.2) (by simpa [mul_assoc] using (hcross_re_im 1).2.2)
  -- Express `|n|², Re(m conj n), |m|²` in terms of `cross3 N Y` and `cross3 M Y`.
  have hdot_perp (A B : Vec3) :
      dot3 A (e 0) * dot3 B (e 0) + dot3 A (e 1) * dot3 B (e 1) =
        sY ^ 2 * dot3 (cross3 A Y) (cross3 B Y) := by
    have hparseval :
        dot3 A (e 0) * dot3 B (e 0) + dot3 A (e 1) * dot3 B (e 1) +
        dot3 A (e 2) * dot3 B (e 2) = dot3 A B := by
      have := hrows
      unfold dot3 at *
      simp only [Fin.sum_univ_three] at this
      have h00 := this 0 0; have h11 := this 1 1; have h22 := this 2 2
      have h01 := this 0 1; have h02 := this 0 2; have h12 := this 1 2
      simp at h00 h11 h22 h01 h02 h12
      linear_combination
        A 0 * B 0 * h00 + A 1 * B 1 * h11 + A 2 * B 2 * h22 +
        (A 0 * B 1 + A 1 * B 0) * h01 + (A 0 * B 2 + A 2 * B 0) * h02 +
        (A 1 * B 2 + A 2 * B 1) * h12
    have hlag : dot3 (cross3 A Y) (cross3 B Y) =
        dot3 A B * dot3 Y Y - dot3 A Y * dot3 B Y := by
      unfold dot3 cross3; dsimp; ring
    have he2_unit : sY ^ 2 * dot3 Y Y = 1 := by
      have := horth 2 2
      simp only [↓reduceIte, he2, dot3] at this ⊢
      linarith
    have hA2 : dot3 A (e 2) = sY * dot3 A Y := by unfold dot3; rw [he2]; dsimp; ring
    have hB2 : dot3 B (e 2) = sY * dot3 B Y := by unfold dot3; rw [he2]; dsimp; ring
    rw [hA2, hB2] at hparseval
    rw [hlag]
    linear_combination hparseval + dot3 A B * (-he2_unit)
  have hdet_eq : (m * starRingEnd ℂ n).im ≠ 0 := by
    have hsq_ne : (dot3 N (e 0) * dot3 M (e 1) - dot3 N (e 1) * dot3 M (e 0)) ^ 2 =
        sY ^ 2 * (dot3 T Y) ^ 2 := by
      have hlag : (dot3 N (e 0) * dot3 M (e 1) - dot3 N (e 1) * dot3 M (e 0)) ^ 2 =
          (dot3 N (e 0) ^ 2 + dot3 N (e 1) ^ 2) * (dot3 M (e 0) ^ 2 + dot3 M (e 1) ^ 2) -
          (dot3 N (e 0) * dot3 M (e 0) + dot3 N (e 1) * dot3 M (e 1)) ^ 2 := by ring
      rw [hlag, show dot3 N (e 0) ^ 2 + dot3 N (e 1) ^ 2 =
            dot3 N (e 0) * dot3 N (e 0) + dot3 N (e 1) * dot3 N (e 1) by ring,
          show dot3 M (e 0) ^ 2 + dot3 M (e 1) ^ 2 =
            dot3 M (e 0) * dot3 M (e 0) + dot3 M (e 1) * dot3 M (e 1) by ring,
          hdot_perp N N, hdot_perp M M, hdot_perp N M]
      have hbt : dot3 (cross3 N Y) (cross3 N Y) * dot3 (cross3 M Y) (cross3 M Y) -
          dot3 (cross3 N Y) (cross3 M Y) ^ 2 = dot3 Y Y * dot3 (cross3 N M) Y ^ 2 := by
        unfold dot3 cross3; dsimp; ring
      have he2_unit : sY ^ 2 * dot3 Y Y = 1 := by
        have := horth 2 2; simp only [↓reduceIte, he2, dot3] at this ⊢; linarith
      calc (sY ^ 2 * dot3 (cross3 N Y) (cross3 N Y)) *
              (sY ^ 2 * dot3 (cross3 M Y) (cross3 M Y)) -
              (sY ^ 2 * dot3 (cross3 N Y) (cross3 M Y)) ^ 2
          = sY ^ 4 * (dot3 (cross3 N Y) (cross3 N Y) * dot3 (cross3 M Y) (cross3 M Y) -
              dot3 (cross3 N Y) (cross3 M Y) ^ 2) := by ring
        _ = sY ^ 2 * (sY ^ 2 * dot3 Y Y) * dot3 (cross3 N M) Y ^ 2 := by
            rw [show dot3 (cross3 N Y) (cross3 N Y) * dot3 (cross3 M Y) (cross3 M Y) -
                dot3 (cross3 N Y) (cross3 M Y) ^ 2 = dot3 Y Y * dot3 (cross3 N M) Y ^ 2 by
                unfold dot3 cross3; dsimp; ring]; ring
        _ = sY ^ 2 * dot3 T Y ^ 2 := by rw [he2_unit, mul_one]
    have him_eq : (m * starRingEnd ℂ n).im =
        dot3 N (e 0) * dot3 M (e 1) - dot3 N (e 1) * dot3 M (e 0) := by
      simp [m, n, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    rw [him_eq]
    intro hz
    rw [hz, zero_pow two_ne_zero] at hsq_ne
    have hpos : 0 < sY ^ 2 * (dot3 T Y) ^ 2 := by positivity
    linarith
  -- Show `n ≠ 0`, `m ≠ 0`, `τ ≠ 0`.
  have hn_ne : n ≠ 0 := fun hz => hdet_eq (by simp [hz])
  have hm_ne : m ≠ 0 := fun hz => hdet_eq (by simp [hz])
  have hτ_ne : τ ≠ 0 := by
    intro hz
    have h0 : dot3 T (e 0) = 0 := congrArg Complex.re hz
    have h1 : dot3 T (e 1) = 0 := congrArg Complex.im hz
    have hsq : dot3 T (e 0) * dot3 T (e 0) + dot3 T (e 1) * dot3 T (e 1) =
        sY ^ 2 * dot3 (cross3 T Y) (cross3 T Y) := hdot_perp T T
    rw [h0, h1] at hsq
    have hpos : 0 < dot3 (cross3 T Y) (cross3 T Y) := by
      by_contra h; push Not at h; unfold dot3 at h
      exact hTpar (funext fun i => by
        fin_cases i <;> dsimp <;>
          nlinarith [sq_nonneg (cross3 T Y 0), sq_nonneg (cross3 T Y 1), sq_nonneg (cross3 T Y 2)])
    have : 0 < sY ^ 2 * dot3 (cross3 T Y) (cross3 T Y) := by positivity
    linarith
  -- Show the discriminant quadratic `W_0 m^2 - 2 W_1 n m + W_2 n^2 ≠ 0`.
  have hQ_ne : (W 0 : ℂ) * m ^ 2 - 2 * (W 1 : ℂ) * n * m + (W 2 : ℂ) * n ^ 2 ≠ 0 := by
    intro hQ
    set ξ : ℂ := m * starRingEnd ℂ n
    set g1 : ℝ := sY ^ 2 * dot3 (cross3 N Y) (cross3 N Y)
    set g2 : ℝ := sY ^ 2 * dot3 (cross3 N Y) (cross3 M Y)
    set g3 : ℝ := sY ^ 2 * dot3 (cross3 M Y) (cross3 M Y)
    have hξ_re : ξ.re = g2 := by
      simp [ξ, m, n, Complex.mul_re, Complex.conj_re, Complex.conj_im, g2]
      linarith [hdot_perp N M]
    have hnn_eq : (n * starRingEnd ℂ n) = (g1 : ℂ) := by
      apply Complex.ext
      · simp only [n, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, g1]
        have := hdot_perp N N; linarith
      · simp only [n, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]; ring
    have hg1_pos : 0 < g1 := by
      have : g1 = dot3 N (e 0) ^ 2 + dot3 N (e 1) ^ 2 := by linarith [hdot_perp N N]
      rw [this]
      by_contra h; push Not at h
      have h0 : dot3 N (e 0) = 0 := by nlinarith [sq_nonneg (dot3 N (e 0)), sq_nonneg (dot3 N (e 1))]
      have h1 : dot3 N (e 1) = 0 := by nlinarith [sq_nonneg (dot3 N (e 0)), sq_nonneg (dot3 N (e 1))]
      exact hn_ne (Complex.ext h0 h1)
    have hnormξ : ξ.re ^ 2 + ξ.im ^ 2 = g1 * g3 := by
      have h1 : ξ.re ^ 2 + ξ.im ^ 2 = (dot3 M (e 0) ^ 2 + dot3 M (e 1) ^ 2) *
          (dot3 N (e 0) ^ 2 + dot3 N (e 1) ^ 2) := by
        simp [ξ, m, n, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      rw [h1]
      have hN := hdot_perp N N; have hM := hdot_perp M M
      dsimp only [g1, g3]; nlinarith
    have hQ' : (W 0 : ℂ) * ξ ^ 2 - 2 * (W 1 : ℂ) * (g1 : ℂ) * ξ + (W 2 : ℂ) * (g1 : ℂ) ^ 2 = 0 := by
      calc (W 0 : ℂ) * ξ ^ 2 - 2 * (W 1 : ℂ) * (g1 : ℂ) * ξ + (W 2 : ℂ) * (g1 : ℂ) ^ 2
          = ((W 0 : ℂ) * m ^ 2 - 2 * (W 1 : ℂ) * n * m + (W 2 : ℂ) * n ^ 2) *
              (starRingEnd ℂ n) ^ 2 := by
            rw [← hnn_eq]; dsimp only [ξ]; ring
        _ = 0 := by rw [hQ, zero_mul]
    have him0 : 2 * ξ.im * (W 0 * g2 - W 1 * g1) = 0 := by
      have h := congrArg Complex.im hQ'
      simp only [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_im, sq, Complex.mul_re, hξ_re,
        show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num] at h
      linarith
    have h12 : W 0 * g2 = W 1 * g1 := by
      have := mul_eq_zero.mp him0
      rcases this with h2 | hsub
      · exfalso; exact hdet_eq (by
          rcases mul_eq_zero.mp h2 with htwo | hi
          · norm_num at htwo
          · exact hi)
      · linarith
    have hre0 : W 0 * (g2 ^ 2 - ξ.im ^ 2) - 2 * W 1 * g1 * g2 + W 2 * g1 ^ 2 = 0 := by
      have h := congrArg Complex.re hQ'
      simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.zero_re, sq, Complex.mul_im, hξ_re,
        show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num] at h
      linarith
    have h02 : W 0 * g3 = W 2 * g1 := by
      have : g1 * (W 2 * g1 - W 0 * g3) = 0 := by
        have hxi2 : g2 ^ 2 + ξ.im ^ 2 = g1 * g3 := by rwa [hξ_re] at hnormξ
        linear_combination hre0 - 2 * g2 * h12 + W 0 * hxi2
      have := (mul_eq_zero.mp this).resolve_left hg1_pos.ne'
      linarith
    have h13 : W 1 * g3 = W 2 * g2 := by
      have : g1 * (W 1 * g3 - W 2 * g2) = 0 := by
        linear_combination -g3 * h12 + g2 * h02
      have := (mul_eq_zero.mp this).resolve_left hg1_pos.ne'
      linarith
    apply hWG; funext k
    fin_cases k <;> simp only [cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.zero_apply]
    · have : sY ^ 2 * (W 1 * dot3 (cross3 M Y) (cross3 M Y) -
          W 2 * dot3 (cross3 N Y) (cross3 M Y)) = 0 := by dsimp only [g2, g3] at h13; linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    · have : sY ^ 2 * (W 2 * dot3 (cross3 N Y) (cross3 N Y) -
          W 0 * dot3 (cross3 M Y) (cross3 M Y)) = 0 := by dsimp only [g1, g3] at h02; linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    · have : sY ^ 2 * (W 0 * dot3 (cross3 N Y) (cross3 M Y) -
          W 1 * dot3 (cross3 N Y) (cross3 N Y)) = 0 := by dsimp only [g1, g2] at h12; linarith
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
  -- Deduce `c = 0` and `d = 0`.
  have hcd : c = 0 ∧ d = 0 := by
    have hWc : (W 0 : ℂ) * c = 0 := by
      have hmul : ((W 0 : ℂ) * m ^ 2 - 2 * (W 1 : ℂ) * n * m + (W 2 : ℂ) * n ^ 2) *
          (2 * ((W 0 : ℂ) * c)) = 0 := by
        dsimp only [p, q, r] at hC0 hC1 hC2
        linear_combination 2 * (W 0 : ℂ) * m * hC2 + (W 0 : ℂ) * n * hC1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hQ_ne)).resolve_left (by norm_num)
    have hWd : (W 2 : ℂ) * d = 0 := by
      have hmul : ((W 0 : ℂ) * m ^ 2 - 2 * (W 1 : ℂ) * n * m + (W 2 : ℂ) * n ^ 2) *
          (2 * ((W 2 : ℂ) * d)) = 0 := by
        dsimp only [p, q, r] at hC0 hC1 hC2
        linear_combination -2 * (W 2 : ℂ) * n * hC0 - (W 2 : ℂ) * m * hC1
      exact (mul_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hQ_ne)).resolve_left (by norm_num)
    by_cases hW0 : W 0 ≠ 0
    · have hc0 : c = 0 := (mul_eq_zero.mp hWc).resolve_left (by exact_mod_cast hW0)
      have hd0 : d = 0 := by
        have : (W 0 : ℂ) * (2 * (m * d)) = 0 := by
          dsimp only [p, q] at hC1; rw [hc0] at hC1; simpa using hC1.symm
        have := (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hW0)
        have := (mul_eq_zero.mp this).resolve_left (by norm_num)
        exact (mul_eq_zero.mp this).resolve_left hm_ne
      exact ⟨hc0, hd0⟩
    · push Not at hW0
      by_cases hW2 : W 2 ≠ 0
      · have hd0 : d = 0 := (mul_eq_zero.mp hWd).resolve_left (by exact_mod_cast hW2)
        have hc0 : c = 0 := by
          have : (W 2 : ℂ) * (2 * (n * c)) = 0 := by
            dsimp only [p, q] at hC1; rw [hd0] at hC1; simpa using hC1
          have := (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hW2)
          have := (mul_eq_zero.mp this).resolve_left (by norm_num)
          exact (mul_eq_zero.mp this).resolve_left hn_ne
        exact ⟨hc0, hd0⟩
      · push Not at hW2
        have hW1 : W 1 ≠ 0 := by
          intro hW1; apply hWG; funext k
          fin_cases k <;> simp [cross3, hW0, hW1, hW2]
        have hc0 : c = 0 := by
          have : (W 1 : ℂ) * (2 * (n * c)) = 0 := by
            dsimp only [p, r] at hC2; rw [hW0] at hC2; simpa using hC2.symm
          have := (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hW1)
          have := (mul_eq_zero.mp this).resolve_left (by norm_num)
          exact (mul_eq_zero.mp this).resolve_left hn_ne
        have hd0 : d = 0 := by
          have : (W 1 : ℂ) * (2 * (m * d)) = 0 := by
            dsimp only [q, r] at hC0; rw [hW2] at hC0; simpa using hC0
          have := (mul_eq_zero.mp this).resolve_left (by exact_mod_cast hW1)
          have := (mul_eq_zero.mp this).resolve_left (by norm_num)
          exact (mul_eq_zero.mp this).resolve_left hm_ne
        exact ⟨hc0, hd0⟩
  have hα0 : α = 0 := (mul_eq_zero.mp hcd.1).resolve_right (pow_ne_zero 2 hτ_ne)
  have hβ0 : β = 0 := (mul_eq_zero.mp hcd.2).resolve_right (pow_ne_zero 2 hτ_ne)
  have hrot_zero (h : Multi 4 → ℝ) (γ : ℂ) (hγ0 : γ = 0)
      (hγ : ∀ i₀ i₁ i₂ i₃ : Fin 3, rot h i₀ i₁ i₂ i₃ =
        if i₀ ≠ 2 ∧ i₁ ≠ 2 ∧ i₂ ≠ 2 ∧ i₃ ≠ 2 then
          (γ * Complex.I ^ (i₀.1 + i₁.1 + i₂.1 + i₃.1)).re
        else 0) : h = 0 := by
    funext a
    obtain ⟨i₀, i₁, i₂, i₃, hi⟩ := exists_count4 a
    rw [← hi]
    change symT h i₀ i₁ i₂ i₃ = 0
    rw [hrot_inv h]
    simp [hγ, hγ0]
  exact Prod.ext (hrot_zero f α hα0 hα) (hrot_zero g β hβ0 hβ)

/-- Existence of a good rational moment-curve direction among `Y_0, ..., Y_7`. -/
private lemma exists_good_direction {N M W : Vec3} (hT : cross3 N M ≠ 0) (hW : W ≠ 0) :
    ∃ j : Fin 8,
      let Y := dirVec j
      Y ≠ 0 ∧ dot3 (cross3 N M) Y ≠ 0 ∧ cross3 (cross3 N M) Y ≠ 0 ∧
      cross3 W
        ![dot3 (cross3 N Y) (cross3 N Y),
          dot3 (cross3 N Y) (cross3 M Y),
          dot3 (cross3 M Y) (cross3 M Y)] ≠ 0 := by
  set T := cross3 N M
  let Gperp (Y : Vec3) : Vec3 :=
    ![dot3 (cross3 N Y) (cross3 N Y),
      dot3 (cross3 N Y) (cross3 M Y),
      dot3 (cross3 M Y) (cross3 M Y)]
  have hT2 : 0 < dot3 T T := by
    by_contra h; push Not at h; unfold dot3 at h
    exact hT (funext fun i => by
      fin_cases i <;> dsimp <;>
        nlinarith [sq_nonneg (T 0), sq_nonneg (T 1), sq_nonneg (T 2)])
  -- `Gperp N = (0, 0, |T|²)`, `Gperp M = (|T|², 0, 0)`, `Gperp (N+M) = (|T|², -|T|², |T|²)`.
  have hGN : Gperp N = ![0, 0, dot3 T T] := by
    funext i; fin_cases i <;> simp [Gperp, dot3, cross3, T] <;> ring
  have hGM : Gperp M = ![dot3 T T, 0, 0] := by
    funext i; fin_cases i <;> simp [Gperp, dot3, cross3, T] <;> ring
  have hGNM : Gperp (N + M) = ![dot3 T T, -dot3 T T, dot3 T T] := by
    funext i; fin_cases i <;> simp [Gperp, dot3, cross3, T] <;> ring
  -- Pick two linearly independent vectors `v, v'` orthogonal to `W`.
  have horth_basis : ∃ v v' : Vec3, dot3 v W = 0 ∧ dot3 v' W = 0 ∧
      ∀ α β : ℝ, (fun k => α * v k + β * v' k) = 0 → α = 0 ∧ β = 0 := by
    by_cases h0 : W 0 ≠ 0
    · refine ⟨![W 1, -W 0, 0], ![W 2, 0, -W 0],
        by unfold dot3; dsimp; ring, by unfold dot3; dsimp; ring, ?_⟩
      intro α β h
      have h1 : α * (-W 0) + β * 0 = 0 := congrFun h 1
      have h2 : α * 0 + β * (-W 0) = 0 := congrFun h 2
      exact ⟨(mul_eq_zero.mp (by linarith)).resolve_right (neg_ne_zero.mpr h0),
             (mul_eq_zero.mp (by linarith)).resolve_right (neg_ne_zero.mpr h0)⟩
    · push Not at h0
      by_cases h1 : W 1 ≠ 0
      · refine ⟨![1, 0, 0], ![0, W 2, -W 1],
          by unfold dot3; simp [h0], by unfold dot3; dsimp; ring, ?_⟩
        intro α β h
        have hc0 : α * 1 + β * 0 = 0 := congrFun h 0
        have hc2 : α * 0 + β * (-W 1) = 0 := congrFun h 2
        exact ⟨by linarith,
               (mul_eq_zero.mp (by linarith)).resolve_right (neg_ne_zero.mpr h1)⟩
      · push Not at h1
        have h2 : W 2 ≠ 0 := by
          intro h2; apply hW; funext i; fin_cases i <;> simp [h0, h1, h2]
        refine ⟨![1, 0, 0], ![0, 1, 0], by unfold dot3; simp [h0], by unfold dot3; simp [h1], ?_⟩
        intro α β h
        have hc0 := congrFun h 0; have hc1 := congrFun h 1
        simp at hc0 hc1
        exact ⟨hc0, hc1⟩
  obtain ⟨v, v', hvW, hv'W, hvv'_ind⟩ := horth_basis
  -- Helper: any quadratic form `q(Y) = dot3 u (Gperp Y)` vanishing at 5 points of `(1, j, j²)`
  -- is a scalar multiple of `Y 1 ^ 2 - Y 0 * Y 2`.
  let qPoly (u : Vec3) : Polynomial ℝ :=
    let g00 := u 0 * (N 1 ^ 2 + N 2 ^ 2) + u 1 * (N 1 * M 1 + N 2 * M 2) + u 2 * (M 1 ^ 2 + M 2 ^ 2)
    let g11 := u 0 * (N 0 ^ 2 + N 2 ^ 2) + u 1 * (N 0 * M 0 + N 2 * M 2) + u 2 * (M 0 ^ 2 + M 2 ^ 2)
    let g22 := u 0 * (N 0 ^ 2 + N 1 ^ 2) + u 1 * (N 0 * M 0 + N 1 * M 1) + u 2 * (M 0 ^ 2 + M 1 ^ 2)
    let g01 := -2 * (u 0 * N 0 * N 1 + u 1 * (N 0 * M 1 + N 1 * M 0) / 2 + u 2 * M 0 * M 1)
    let g02 := -2 * (u 0 * N 0 * N 2 + u 1 * (N 0 * M 2 + N 2 * M 0) / 2 + u 2 * M 0 * M 2)
    let g12 := -2 * (u 0 * N 1 * N 2 + u 1 * (N 1 * M 2 + N 2 * M 1) / 2 + u 2 * M 1 * M 2)
    Polynomial.C g00 + Polynomial.C g01 * Polynomial.X +
      Polynomial.C (g11 + g02) * Polynomial.X ^ 2 +
      Polynomial.C g12 * Polynomial.X ^ 3 + Polynomial.C g22 * Polynomial.X ^ 4
  have hqPoly_eval (u : Vec3) (t : ℝ) :
      (qPoly u).eval t = dot3 u (Gperp ![1, t, t ^ 2]) := by
    simp only [qPoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, Gperp, dot3, cross3, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring
  have hqPoly_deg (u : Vec3) : (qPoly u).natDegree ≤ 4 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    unfold qPoly
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    simp [show k ≠ 0 by omega, show k ≠ 1 by omega, show k ≠ 2 by omega,
      show k ≠ 3 by omega, show k ≠ 4 by omega]
  have hqPoly_zero_imp (u : Vec3) (hz : qPoly u = 0) :
      ∃ c : ℝ, ∀ Y : Vec3, dot3 u (Gperp Y) = c * (Y 1 ^ 2 - Y 0 * Y 2) := by
    have hc (k : ℕ) : (qPoly u).coeff k = 0 := by rw [hz, Polynomial.coeff_zero]
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3; have h4 := hc 4
    simp only [qPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h0 h1 h2 h3 h4
    norm_num at h0 h1 h2 h3 h4
    refine ⟨u 0 * (N 0 ^ 2 + N 2 ^ 2) + u 1 * (N 0 * M 0 + N 2 * M 2) + u 2 * (M 0 ^ 2 + M 2 ^ 2),
      fun Y => ?_⟩
    simp only [Gperp, dot3, cross3, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    linear_combination
      Y 0 ^ 2 * h0 + (-2 * Y 0 * Y 1) * h1 + Y 0 * Y 2 * h2 + (-2 * Y 1 * Y 2) * h3 + Y 2 ^ 2 * h4
  -- At least one of `qPoly v`, `qPoly v'` is nonzero!
  have hq_nz : qPoly v ≠ 0 ∨ qPoly v' ≠ 0 := by
    by_contra h; push Not at h
    obtain ⟨c, hc⟩ := hqPoly_zero_imp v h.1
    obtain ⟨c', hc'⟩ := hqPoly_zero_imp v' h.2
    have ⟨α, β, hαβ_ne, hzero_all⟩ : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
        ∀ Y : Vec3, dot3 (fun k => α * v k + β * v' k) (Gperp Y) = 0 := by
      by_cases hc0 : c = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, fun Y => by
          simp [dot3]; have := hc Y; simp [dot3, hc0] at this; linarith⟩
      · exact ⟨c', -c, Or.inr (neg_ne_zero.mpr hc0), fun Y => by
          have h1 := hc Y; have h2 := hc' Y
          unfold dot3 at h1 h2 ⊢; linear_combination c' * h1 - c * h2⟩
    set u : Vec3 := fun k => α * v k + β * v' k
    have huN := hzero_all N
    have huM := hzero_all M
    have huNM := hzero_all (N + M)
    rw [hGN] at huN; rw [hGM] at huM; rw [hGNM] at huNM
    simp only [dot3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_zero, zero_add, add_zero] at huN huM huNM
    have hu2 : u 2 = 0 := (mul_eq_zero.mp huN).resolve_right hT2.ne'
    have hu0 : u 0 = 0 := (mul_eq_zero.mp huM).resolve_right hT2.ne'
    have hu1 : u 1 = 0 := by
      have : -(u 1 * dot3 T T) = 0 := by rw [hu0, hu2] at huNM; unfold dot3; linarith
      exact (mul_eq_zero.mp (neg_eq_zero.mp this)).resolve_right hT2.ne'
    have hboth := hvv'_ind α β (funext fun i => by fin_cases i <;> tauto)
    rcases hαβ_ne with h1 | h2
    · exact h1 hboth.1
    · exact h2 hboth.2
  -- Choose the nonzero polynomial `q ∈ {qPoly v, qPoly v'}` (degree ≤ 4, at most 4 roots).
  obtain ⟨u, huW, hu_ne⟩ : ∃ u : Vec3, dot3 u W = 0 ∧ qPoly u ≠ 0 := by
    rcases hq_nz with h | h
    · exact ⟨v, hvW, h⟩
    · exact ⟨v', hv'W, h⟩
  -- Define `pT(t) = T · (1, t, t²)` (nonzero, degree ≤ 2, at most 2 roots).
  let pT : Polynomial ℝ :=
    Polynomial.C (T 0) + Polynomial.C (T 1) * Polynomial.X + Polynomial.C (T 2) * Polynomial.X ^ 2
  have hpT_eval (t : ℝ) : pT.eval t = dot3 T ![1, t, t ^ 2] := by
    simp [pT, dot3]
  have hpT_deg : pT.natDegree ≤ 2 := by unfold pT; compute_degree!
  have hpT_ne : pT ≠ 0 := by
    intro hz
    have hc (k : ℕ) : pT.coeff k = 0 := by rw [hz, Polynomial.coeff_zero]
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2
    simp only [pT, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C] at h0 h1 h2
    norm_num at h0 h1 h2
    exact hT (funext fun i => by fin_cases i <;> simp [h0, h1, h2])
  -- Bad set 1: `dot3 T (dirVec j) = 0` (size ≤ 2).
  let bad1 : Finset (Fin 8) := Finset.univ.filter fun j => dot3 T (dirVec j) = 0
  have hbad1_card : bad1.card ≤ 2 := by
    have hinj : Function.Injective (fun j : Fin 8 => (j.1 : ℝ)) := by
      intro a b hab
      exact Fin.ext (Nat.cast_injective hab)
    have hsub : bad1.image (fun j : Fin 8 => (j.1 : ℝ)) ⊆ pT.roots.toFinset := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hpT_ne, Polynomial.IsRoot.def,
        hpT_eval]
      exact (Finset.mem_filter.mp hj).2
    calc bad1.card = (bad1.image (fun j : Fin 8 => (j.1 : ℝ))).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ pT.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ pT.roots.card := Multiset.toFinset_card_le _
      _ ≤ pT.natDegree := Polynomial.card_roots' pT
      _ ≤ 2 := hpT_deg
  -- Bad set 2: `cross3 T (dirVec j) = 0` (size ≤ 1, since any two `dirVec` are independent).
  let bad2 : Finset (Fin 8) := Finset.univ.filter fun j => cross3 T (dirVec j) = 0
  have hbad2_card : bad2.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    have hca := (Finset.mem_filter.mp ha).2
    have hcb := (Finset.mem_filter.mp hb).2
    have ha2 : T 1 = (a.1 : ℝ) * T 0 := by
      have := congrFun hca 2; simp [cross3, dirVec] at this; linarith
    have hb2 : T 1 = (b.1 : ℝ) * T 0 := by
      have := congrFun hcb 2; simp [cross3, dirVec] at this; linarith
    have ha1 : T 2 = (a.1 : ℝ) ^ 2 * T 0 := by
      have := congrFun hca 1; simp [cross3, dirVec] at this; linarith
    have hT0 : T 0 ≠ 0 := by
      intro h0; apply hT; funext i; fin_cases i <;> simp [h0, ha2, ha1]
    have hab : (a.1 : ℝ) = (b.1 : ℝ) := by
      have : ((a.1 : ℝ) - (b.1 : ℝ)) * T 0 = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_right hT0]
    ext; exact_mod_cast hab
  -- Bad set 3: `dot3 u (Gperp (dirVec j)) = 0` (size ≤ 4).
  let bad3 : Finset (Fin 8) := Finset.univ.filter fun j => dot3 u (Gperp (dirVec j)) = 0
  have hbad3_card : bad3.card ≤ 4 := by
    have hinj : Function.Injective (fun j : Fin 8 => (j.1 : ℝ)) := by
      intro a b hab
      exact Fin.ext (Nat.cast_injective hab)
    have hsub : bad3.image (fun j : Fin 8 => (j.1 : ℝ)) ⊆ (qPoly u).roots.toFinset := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
      simp only [Multiset.mem_toFinset, Polynomial.mem_roots hu_ne, Polynomial.IsRoot.def,
        hqPoly_eval]
      exact (Finset.mem_filter.mp hj).2
    calc bad3.card = (bad3.image (fun j : Fin 8 => (j.1 : ℝ))).card :=
            (Finset.card_image_of_injective _ hinj).symm
      _ ≤ (qPoly u).roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ (qPoly u).roots.card := Multiset.toFinset_card_le _
      _ ≤ (qPoly u).natDegree := Polynomial.card_roots' (qPoly u)
      _ ≤ 4 := hqPoly_deg u
  -- `|bad1 ∪ bad2 ∪ bad3| ≤ 2 + 1 + 4 = 7 < 8`, so a good `j : Fin 8` exists!
  have hunion : (bad1 ∪ bad2 ∪ bad3).card < (Finset.univ : Finset (Fin 8)).card := by
    have h1 := Finset.card_union_le (bad1 ∪ bad2) bad3
    have h2 := Finset.card_union_le bad1 bad2
    have h8 : (Finset.univ : Finset (Fin 8)).card = 8 := by decide
    omega
  have hne : (Finset.univ \ (bad1 ∪ bad2 ∪ bad3)).Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hempty
    have hsub : Finset.univ ⊆ bad1 ∪ bad2 ∪ bad3 := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have := Finset.card_le_card hsub
    omega
  obtain ⟨j, hj⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union, bad1, bad2, bad3,
    Finset.mem_filter] at hj
  push Not at hj
  refine ⟨j, ?_, hj.1.1, hj.1.2, ?_⟩
  · intro hz; have := congrFun hz 0; norm_num [dirVec] at this
  · intro hcross
    have hdot_u : dot3 u (Gperp (dirVec j)) = 0 := by
      -- Since `u ⊥ W` and `W ≠ 0`, `cross3 W g = 0` forces `g ∥ W`, hence `u · g = 0`.
      set g := Gperp (dirVec j)
      have hW2 : 0 < dot3 W W := by
        by_contra h; push Not at h; unfold dot3 at h
        exact hW (funext fun i => by
          fin_cases i <;> dsimp <;>
            nlinarith [sq_nonneg (W 0), sq_nonneg (W 1), sq_nonneg (W 2)])
      have hpar (k : Fin 3) : dot3 W W * g k = dot3 W g * W k := by
        have c0 := congrFun hcross 0
        have c1 := congrFun hcross 1
        have c2 := congrFun hcross 2
        change W 1 * g 2 - W 2 * g 1 = 0 at c0
        change W 2 * g 0 - W 0 * g 2 = 0 at c1
        change W 0 * g 1 - W 1 * g 0 = 0 at c2
        fin_cases k
        · change (W 0 * W 0 + W 1 * W 1 + W 2 * W 2) * g 0 =
            (W 0 * g 0 + W 1 * g 1 + W 2 * g 2) * W 0
          linear_combination -W 1 * c2 + W 2 * c1
        · change (W 0 * W 0 + W 1 * W 1 + W 2 * W 2) * g 1 =
            (W 0 * g 0 + W 1 * g 1 + W 2 * g 2) * W 1
          linear_combination -W 2 * c0 + W 0 * c2
        · change (W 0 * W 0 + W 1 * W 1 + W 2 * W 2) * g 2 =
            (W 0 * g 0 + W 1 * g 1 + W 2 * g 2) * W 2
          linear_combination -W 0 * c1 + W 1 * c0
      have : dot3 W W * dot3 u g = 0 := by
        have h0 := hpar 0; have h1 := hpar 1; have h2 := hpar 2
        unfold dot3 at huW h0 h1 h2 ⊢
        linear_combination u 0 * h0 + u 1 * h1 + u 2 * h2 + (W 0 * g 0 + W 1 * g 1 + W 2 * g 2) * huW
      exact (mul_eq_zero.mp this).resolve_left hW2.ne'
    exact hj.2 hdot_u

/-- Universal full-column-rank theorem (`thm:chain-tree(1)`):
for every nondegenerate state `(N, M, W)` in `ℝ³` with `N ×₃ M ≠ 0` and `W ≠ 0`,
there exists a rational moment-curve direction `Y_j = (1, j, j²)` (`0 ≤ j ≤ 7`)
such that the `41 × 30` order-4 prolongation matrix has exact column rank `30`. -/
theorem exists_dir_rank_30 {N M W : Vec3} (hT : cross3 N M ≠ 0) (hW : W ≠ 0) :
    ∃ j : Fin 8,
      Module.finrank ℝ (LinearMap.range (prolongMatrix4 N M W (dirVec j)).mulVecLin) = 30 ∧
      Function.Injective (prolongMatrix4 N M W (dirVec j)).mulVecLin := by
  obtain ⟨j, hY, hTY, hTpar, hWG⟩ := exists_good_direction hT hW
  have hinj_lin : Function.Injective (prolongLin N M W (dirVec j)) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    exact kernel_trivial_of_good hY hTY hTpar hWG
  refine ⟨j, ?_, ?_⟩
  · rw [matrix_rank_eq_lin_rank, LinearMap.finrank_range_of_inj hinj_lin]
    exact prolong_dims.1
  · rw [matrix_mulVecLin_eq]
    exact codEquiv.injective.comp (hinj_lin.comp domEquiv.symm.injective)

end Heat.Global.ChainProlong
