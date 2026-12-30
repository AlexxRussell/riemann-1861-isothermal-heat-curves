module

public import Heat.Flows.Geometry
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Affine tests for the two ranks. All tests use the same set of spatial points,
so the distinction between a connected component and a complete fibre is explicit. -/

noncomputable section
namespace Heat.Flows
open Matrix Module

lemma dot₃ (u v : Point) :
    u ⬝ᵥ v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [dotProduct, Fin.sum_univ_three]

private lemma as_dot (f : Point →ₗ[ℝ] ℝ) : ∃ v : Point, ∀ u, f u = v ⬝ᵥ u := by
  let e : Point := ![1,0,0]
  let d : Point := ![0,1,0]
  let k : Point := ![0,0,1]
  refine ⟨![f e,f d,f k], fun u => ?_⟩
  have hu : u 0 • e + u 1 • d + u 2 • k = u := by
    funext i
    fin_cases i <;> simp [e,d,k]
  calc
    f u = f (u 0 • e + u 1 • d + u 2 • k) := congrArg f hu.symm
    _ = _ := by rw [dot₃]; simp [mul_comm]

variable {a b : Scalar} {s t : Set Point} {x y z : Point}

theorem rankOn_mono (a b : Scalar) (hs : s ⊆ t) : rankOn a b s ≤ rankOn a b t :=
  Nat.add_le_add_left (Submodule.finrank_mono
    (vectorSpan_mono ℝ (Set.image_mono hs))) 1

theorem arcRank_le_globalRank (a b : Scalar) (B : Set Point) (x : Point) :
    arcRank a b B x ≤ globalRank a b B x :=
  rankOn_mono a b (connectedComponentIn_subset _ _)

theorem rankOn_le_four (a b : Scalar) (s : Set Point) : rankOn a b s ≤ 4 := by
  have h := Submodule.finrank_mono
    (show vectorSpan ℝ (gram a b '' s) ≤ (⊤ : Submodule ℝ Point) from le_top)
  simp [Point] at h
  unfold rankOn
  exact Nat.add_le_add_left h 1

theorem rankOn_one (h : ∀ x ∈ s, ∀ y ∈ s, gram a b x = gram a b y) :
    rankOn a b s = 1 := by
  have hs : (gram a b '' s).Subsingleton := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact h x hx y hy
  simp [rankOn, vectorSpan_of_subsingleton ℝ hs]

lemma gram_sub_mem (a b : Scalar) (hx : x ∈ s) (hy : y ∈ s) :
    gram a b x - gram a b y ∈ vectorSpan ℝ (gram a b '' s) :=
  vsub_mem_vectorSpan ℝ (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hy)

theorem two_le_rankOn (hx : x ∈ s) (hy : y ∈ s) (h : gram a b y ≠ gram a b x) :
    2 ≤ rankOn a b s := by
  have hm : Submodule.span ℝ {gram a b y - gram a b x} ≤ vectorSpan ℝ (gram a b '' s) :=
    (Submodule.span_singleton_le_iff_mem ..).mpr (gram_sub_mem a b hy hx)
  have hf := Submodule.finrank_mono hm
  rw [finrank_span_singleton (sub_ne_zero.mpr h)] at hf
  exact Nat.add_le_add_left hf 1

theorem rankOn_le_two (hx : x ∈ s) {v : Point} (hv : v ≠ 0)
    (h : ∀ y ∈ s, ∃ r : ℝ, gram a b y - gram a b x = r • v) :
    rankOn a b s ≤ 2 := by
  have hm : vectorSpan ℝ (gram a b '' s) ≤ Submodule.span ℝ {v} := by
    rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_image_of_mem (gram a b) hx),
      Submodule.span_le]
    rintro _ ⟨_, ⟨y,hy,rfl⟩,rfl⟩
    obtain ⟨r,hr⟩ := h y hy
    exact Submodule.mem_span_singleton.mpr ⟨r,hr.symm⟩
  have hf := Submodule.finrank_mono hm
  rw [finrank_span_singleton hv] at hf
  exact Nat.add_le_add_left hf 1

theorem three_le_rankOn (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s)
    (h : (gram a b y - gram a b x) ⨯₃ (gram a b z - gram a b x) ≠ 0) :
    3 ≤ rankOn a b s := by
  have hne : gram a b y ≠ gram a b x := by
    intro he
    apply h
    rw [he,sub_self,map_zero,LinearMap.zero_apply]
  have hlo := two_le_rankOn hx hy hne
  unfold rankOn at *
  by_contra hn
  have hf : finrank ℝ (vectorSpan ℝ (gram a b '' s)) = 1 := by omega
  have hs := eq_span_singleton_of_mem_of_finrank_eq_one hf
    (gram_sub_mem a b hy hx) (sub_ne_zero.mpr hne)
  have hm := gram_sub_mem a b hz hx
  rw [hs,Submodule.mem_span_singleton] at hm
  obtain ⟨c,hc⟩ := hm
  apply h
  rw [← hc,map_smul,cross_self,smul_zero]

/-- A single nontrivial affine relation is the precise obstruction to rank four. -/
theorem rankOn_four_iff (hx : x ∈ s) :
    rankOn a b s = 4 ↔
      ∀ v : Point, (∀ y ∈ s, v ⬝ᵥ gram a b y = v ⬝ᵥ gram a b x) → v = 0 := by
  have htop : rankOn a b s = 4 ↔ vectorSpan ℝ (gram a b '' s) = ⊤ := by
    rw [Submodule.eq_top_iff_finrank_eq]
    have hdim : finrank ℝ Point = 3 := by simp [Point]
    rw [hdim]
    unfold rankOn
    omega
  rw [htop]
  constructor
  · intro hs v hv
    let L : Point →ₗ[ℝ] ℝ :=
      { toFun := fun w => v ⬝ᵥ w
        map_add' := fun u w => dotProduct_add v u w
        map_smul' := fun c w => dotProduct_smul c v w }
    have hm : vectorSpan ℝ (gram a b '' s) ≤ LinearMap.ker L := by
      rw [vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_image_of_mem (gram a b) hx),
        Submodule.span_le]
      rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
      change v ⬝ᵥ (gram a b y - gram a b x) = 0
      rw [dotProduct_sub,hv y hy,sub_self]
    apply dotProduct_eq_zero
    intro w
    exact hm (show w ∈ vectorSpan ℝ (gram a b '' s) by rw [hs]; exact Submodule.mem_top)
  · intro h
    by_contra hn
    obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
    obtain ⟨v,hv⟩ := as_dot f
    have hv0 : v = 0 := h v (by
      intro y hy
      have hd : f (gram a b y - gram a b x) = 0 := hk (gram_sub_mem a b hy hx)
      rw [map_sub,hv,hv,sub_eq_zero] at hd
      exact hd)
    apply hf
    ext w
    simp [hv,hv0]

theorem rankOn_le_three (hx : x ∈ s) {v : Point} (hv : v ≠ 0)
    (h : ∀ y ∈ s, v ⬝ᵥ gram a b y = v ⬝ᵥ gram a b x) : rankOn a b s ≤ 3 := by
  have hn : rankOn a b s ≠ 4 := fun h4 => hv ((rankOn_four_iff hx).mp h4 v h)
  have := rankOn_le_four a b s
  omega


/-- A direction belongs to the difference space if every affine relation
annihilates it. This avoids choosing three special points on a curved fibre. -/
theorem mem_directions (hx : x ∈ s) {d : Point}
    (h : ∀ v : Point, (∀ y ∈ s, v ⬝ᵥ gram a b y = v ⬝ᵥ gram a b x) → v ⬝ᵥ d = 0) :
    d ∈ vectorSpan ℝ (gram a b '' s) := by
  by_contra hn
  obtain ⟨f,hf,hk⟩ := Submodule.exists_le_ker_of_notMem hn
  obtain ⟨v,hv⟩ := as_dot f
  apply hf
  rw [hv]
  apply h
  intro y hy
  have he : f (gram a b y - gram a b x) = 0 := hk (gram_sub_mem a b hy hx)
  rwa [map_sub,hv,hv,sub_eq_zero] at he

theorem three_le_of_normals (hx : x ∈ s) {d e : Point} (hne : d ⨯₃ e ≠ 0)
    (h : ∀ v : Point, (∀ y ∈ s, v ⬝ᵥ gram a b y = v ⬝ᵥ gram a b x) →
      v ⬝ᵥ d = 0 ∧ v ⬝ᵥ e = 0) : 3 ≤ rankOn a b s := by
  have hd := mem_directions (a := a) (b := b) hx (d := d) (fun v hv => (h v hv).1)
  have he := mem_directions (a := a) (b := b) hx (d := e) (fun v hv => (h v hv).2)
  have hs : Submodule.span ℝ {d,e} ≤ vectorSpan ℝ (gram a b '' s) := by
    rw [Submodule.span_le]
    rintro y (rfl | hy)
    · exact hd
    · exact (Set.mem_singleton_iff.mp hy).symm ▸ he
  have hf := finrank_span_eq_card (crossProduct_ne_zero_iff_linearIndependent.mp hne)
  rw [Matrix.range_cons_cons_empty,Fintype.card_fin] at hf
  have hu := Submodule.finrank_mono hs
  rw [hf] at hu
  exact Nat.add_le_add_left hu 1

end Heat.Flows
