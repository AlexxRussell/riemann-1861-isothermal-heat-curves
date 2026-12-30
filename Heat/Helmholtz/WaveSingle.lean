module

public import Heat.Helmholtz.WaveKernel

@[expose] public section

/-! A single balanced conjugate pair is necessary and sufficient for a nonzero homogeneous symbol. -/

noncomputable section
namespace Heat.Helmholtz.Wave
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Heat.Helmholtz.Invertible

open Conic Polynomial
open scoped Polynomial

open Complex
variable {p : Point} {n d : ℕ} {c z : ℂ} {w q : Direction} {P : RingC}
  {G : Fin 3 → germs p} {s : Invertible.Sheet G}


def Single (s : Invertible.Sheet G) :=
  ∃ w, Isotropic w ∧ Fails G w ∧ Balanced s w ∧
    ∀ q, Isotropic q → Fails G q → q ⬝ᵥ w = 0 ∨ q ⬝ᵥ star w = 0

lemma single_of_exception {a : ℂ} (hs : Valid s) (he : Exceptional a G z) : Single s := by
  refine ⟨_,pole_null _ _,he.fails,he.balanced hs,?_⟩
  intro q hq hf
  by_cases ht : q ⬝ᵥ pole a z = 0
  · exact Or.inl ht
  right
  have hh := reflected_dot (star q) (pole a z)
  rw [star_star,he.opposite hs hq hf ht,star_zero] at hh
  exact hh

def normalVector (G : Fin 3 → germs p) (w : Direction) :=
  symbolC w G 0 ⨯₃ symbolC w G 1

lemma normal_ne (s : Invertible.Sheet G) (hw : Isotropic w) (hh : axisC G ⬝ᵥ w ≠ 0) :
    normalVector G w ≠ 0 := by
  have h₀ : normalVector G w 0 = (axisC G ⬝ᵥ w)^2 * J w 1 s.l := by
    simp [normalVector,s.graph.symbol,cross_apply,graphRow,leib,nextC,jets,vectorJets,
      alongC_zero,axisC]
    ring
  have h₁ : normalVector G w 1 = -(axisC G ⬝ᵥ w)^2 * J w 1 s.m := by
    simp [normalVector,s.graph.symbol,cross_apply,graphRow,leib,nextC,jets,vectorJets,
      alongC_zero,axisC]
    ring
  intro he
  rw [he] at h₀ h₁
  rcases s.visible hw with hn|hn
  · exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hh)) hn h₁.symm
  exact mul_ne_zero (pow_ne_zero _ hh) hn h₀.symm

lemma normal_extra (s : Invertible.Sheet G) (q w : Direction) :
    normalVector G w ⬝ᵥ additional G q w =
      -(axisC G ⬝ᵥ w)^3 * (q ⬝ᵥ w)^3 * (response s w ⬝ᵥ q) := by
  rw [normalVector,dotProduct,Fin.sum_univ_three,response_dot]
  simp [additional,cross_apply,s.graph.symbol,graphRow,leib,nextC,jets,vectorJets,alongC_zero,axisC]
  ring

lemma normal_base (hf : Fails G w) : Base G w (normalVector G w) := by
  intro k hk
  have hh := hf 0 (by decide) 1 (by decide) k hk
  rw [normalVector,dotProduct_comm,triple_product_permutation]
  exact hh

lemma Single.kernel (h : Single s) (hs : Valid s) :
    ∃ w V, Isotropic w ∧ V ≠ 0 ∧ SymbolKernel G w V := by
  obtain ⟨w,hw,hf,hb,hp⟩ := h
  refine ⟨w,normalVector G w,hw,normal_ne s hw (hs.nonhorizontal hw hf),
    normal_base hf,?_⟩
  intro q hq hd
  rw [normal_extra s]
  rcases hp q hq hd with ht|ht
  · rw [ht,zero_pow (by decide : 3 ≠ 0),mul_zero,zero_mul]
  obtain ⟨c,_,hc⟩ := null_parallel hq (star_iso hw) ht
  rw [hc,dotProduct_smul,hb,smul_zero,mul_zero]

end Heat.Helmholtz.Wave
