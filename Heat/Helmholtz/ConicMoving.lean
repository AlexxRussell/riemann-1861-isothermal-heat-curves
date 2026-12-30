module

public import Heat.Helmholtz.ConicChain

@[expose] public section

/-! The moving rank-one case uses just the rows of orders zero through four. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


variable {p : Point} {G : Fin 3 → germs p} {m l ρ χ : germs p}

structure Curve (G : Fin 3 → germs p) (m l ρ χ : germs p) : Prop where
  graph : Graph G m l ∨ Graph G l m
  first : Line.grad l = ρ • Line.grad m
  second : Line.grad ρ = χ • Line.grad m
  nonzero : ev χ ≠ 0

lemma graph_flip (x y t : SeqC) (i j k : ℕ) :
    let a := graphRow x y t
    let b := graphRow y x t
    volumeC (b i) (b j) (b k) = -volumeC (a i) (a j) (a k) := by
  simp [graphRow,volumeC_formula]
  ring

lemma Curve.minor (h : Curve G m l ρ χ) (w : Direction) (i j k : ℕ)
    (hd : let a := graphRow (jets w m) (jets w l) (vectorJets w (tangent G))
          volumeC (a i) (a j) (a k) ≠ 0) : detC w G i j k ≠ 0 := by
  rcases h.graph with he|he
  · rw [he.det]
    exact hd
  rw [he.det,graph_flip]
  exact neg_ne_zero.mpr hd

lemma Curve.regular (h : Curve G m l ρ χ) (w : Direction)
    (ht : alongC w 0 (tangent G) ≠ 0) (hm : J w 1 m ≠ 0) : detC w G 0 1 2 ≠ 0 := by
  apply h.minor
  dsimp only
  rw [det012 (tail_of_grad w h.first) (tail_of_grad w h.second)]
  exact mul_ne_zero (mul_ne_zero h.nonzero (pow_ne_zero _ hm)) (pow_ne_zero _ ht)

lemma Curve.horizontal (h : Curve G m l ρ χ) (w : Direction)
    (ht : alongC w 0 (tangent G) = 0) (ht' : alongC w 1 (tangent G) ≠ 0)
    (hm : J w 1 m ≠ 0) : detC w G 1 2 3 ≠ 0 := by
  apply h.minor
  dsimp only
  have hz : vectorJets w (tangent G) 0 = 0 := ht
  rw [det123 (tail_of_grad w h.first) (tail_of_grad w h.second) hz]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h.nonzero)
    (pow_ne_zero _ hm)) (pow_ne_zero _ ht')

lemma Curve.critical (h : Curve G m l ρ χ) (w : Direction)
    (ht : alongC w 0 (tangent G) ≠ 0) (hm : J w 1 m = 0) (hm' : J w 2 m ≠ 0) :
    detC w G 0 2 4 ≠ 0 := by
  apply h.minor
  dsimp only
  have hz : jets w m 1 = 0 := hm
  rw [det024 (tail_of_grad w h.first) (tail_of_grad w h.second) hz]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) h.nonzero)
    (pow_ne_zero _ hm')) (pow_ne_zero _ ht)

theorem Curve.intrinsic (h : Curve G m l ρ χ)
    (hw : ∃ w, Isotropic w ∧ alongC w 0 (tangent G) ≠ 0 ∧ J w 1 m ≠ 0)
    (ht : ∀ w, Isotropic w → alongC w 0 (tangent G) = 0 →
      alongC w 1 (tangent G) ≠ 0 ∧ J w 1 m ≠ 0)
    (hm : ∀ w, Isotropic w → J w 1 m = 0 → J w 2 m ≠ 0) :
    Intrinsic G := by
  obtain ⟨w,hw,hv,hn⟩ := hw
  refine ⟨⟨w,hw,h.regular w hv hn⟩,?_⟩
  intro z hz
  by_cases h₁ : alongC z 0 (tangent G) = 0
  · obtain ⟨hd,he⟩ := ht z hz h₁
    exact ⟨1,by decide,2,by decide,3,by decide,h.horizontal z h₁ hd he⟩
  by_cases h₂ : J z 1 m = 0
  · exact ⟨0,by decide,2,by decide,4,by decide,h.critical z h₁ h₂ (hm z hz h₂)⟩
  exact ⟨0,by decide,1,by decide,2,by decide,h.regular z h₁ h₂⟩

end Heat.Helmholtz.Conic
