module

public import Heat.Flows.Reduction

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


variable {a b : Scalar} {p : Point} {B : Set Point} {F : Labels → ℝ}

lemma pair_diff (ha : DifferentiableAt ℝ a p) (hb : DifferentiableAt ℝ b p) :
    DifferentiableAt ℝ (pair a b) p := by
  apply differentiableAt_pi.mpr
  intro i
  fin_cases i
  · exact ha
  · exact hb

/-- A function is basic on arcs if it is constant on each connected
component of every fibre in the domain. -/
def basicOnArcs (a b : Scalar) (B : Set Point) {V : Type*} (g : Point → V) :=
  ∀ p ∈ B, basicOn (connectedComponentIn (fibre a b B p) p) g

lemma on_components {V : Type*} {g : Point → V}
    (h : ∀ p ∈ B, ∀ q ∈ B, pair a b p = pair a b q → g p = g q) :
    basicOnArcs a b B g := by
  intro p _ x hx y hy
  obtain ⟨hx,hax,hbx⟩ := connectedComponentIn_subset (fibre a b B p) p hx
  obtain ⟨hy,hay,hby⟩ := connectedComponentIn_subset (fibre a b B p) p hy
  exact h x hx y hy (by rw [pair,pair,hax,hbx,hay,hby])

/-- Vanishing of the label Hessian on a dense set forces one affine
profile on the whole connected domain, including across different
sheets of the same label. -/
theorem affine_of_dense {D : Set Point} (ho : IsOpen B) (hc : IsPreconnected B)
    (ha : ∀ p ∈ B, DifferentiableAt ℝ a p) (hb : ∀ p ∈ B, DifferentiableAt ℝ b p)
    (hf : ∀ p ∈ B, ContDiffAt ℝ 2 F (pair a b p))
    (hDB : D ⊆ B) (hBD : B ⊆ closure D) (hz : ∀ p ∈ D, Hess F (pair a b p) = 0) :
    ∃ (L : Labels →L[ℝ] ℝ) (c : ℝ), ∀ p ∈ B, F (pair a b p) = L (pair a b p) + c := by
  let q := pair a b
  have hq (p) (hp : p ∈ B) : DifferentiableAt ℝ q p := pair_diff (ha p hp) (hb p hp)
  have h' (p) (hp : p ∈ B) : ContDiffAt ℝ 1 (fderiv ℝ F) (q p) :=
    (hf p hp).fderiv_right (by norm_num)
  have hh : ContinuousOn (Hess F ∘ q) B := by
    intro p hp
    have h₂ := (h' p hp).fderiv_right (by norm_num : (0 : WithTop ℕ∞)+1 ≤ 1)
    exact (h₂.continuousAt.comp (hq p hp).continuousAt).continuousWithinAt
  have he : EqOn (Hess F ∘ q) 0 B := by
    have hs : EqOn (Hess F ∘ q) 0 D := fun p hp => hz p hp
    exact hs.of_subset_closure hh continuousOn_const hDB hBD
  have h₁ (p) (hp : p ∈ B) := (h' p hp).differentiableAt (by decide)
  have hg : DifferentiableOn ℝ (fderiv ℝ F ∘ q) B :=
    fun p hp => ((h₁ p hp).comp p (hq p hp)).differentiableWithinAt
  have hgz : EqOn (fderiv ℝ (fderiv ℝ F ∘ q)) 0 B := by
    intro p hp
    have hpp : fderiv ℝ (fderiv ℝ F) (q p) = 0 := he hp
    rw [fderiv_comp p (h₁ p hp) (hq p hp),hpp]
    rfl
  obtain ⟨L,hL⟩ := ho.exists_is_const_of_fderiv_eq_zero hc hg hgz
  have hd (p) (hp : p ∈ B) := (hf p hp).differentiableAt (by decide)
  have hdiff : DifferentiableOn ℝ (F ∘ q) B :=
    fun p hp => ((hd p hp).comp p (hq p hp)).differentiableWithinAt
  have hlin : DifferentiableOn ℝ (L ∘ q) B :=
    fun p hp => (L.differentiableAt.comp p (hq p hp)).differentiableWithinAt
  have hdL : EqOn (fderiv ℝ (F ∘ q)) (fderiv ℝ (L ∘ q)) B := by
    intro p hp
    have heq : fderiv ℝ F (q p) = L := hL p hp
    rw [fderiv_comp p (hd p hp) (hq p hp),fderiv_comp p L.differentiableAt (hq p hp),
      heq,L.hasFDerivAt.fderiv]
  obtain ⟨c,hc⟩ := ho.exists_eq_add_of_fderiv_eq hc hdiff hlin hdL
  exact ⟨L,c,fun _ hp => hc hp⟩


theorem affine_of_rank_four (ho : IsOpen B) (hc : IsPreconnected B)
    (ha : ∀ p ∈ B, ContDiffAt ℝ 2 a p) (hb : ∀ p ∈ B, ContDiffAt ℝ 2 b p)
    (hf : ∀ p ∈ B, ContDiffAt ℝ 2 F (pair a b p))
    (hd : basicOnArcs a b B (drift a b))
    (hu : basicOnArcs a b B (laplacian (F ∘ pair a b)))
    (hr : B ⊆ closure {p | p ∈ B ∧ arcRank a b B p = 4}) :
    ∃ r s c : ℝ, ∀ p ∈ B, F (pair a b p) = r*a p + s*b p + c := by
  have hz : ∀ p ∈ {p | p ∈ B ∧ arcRank a b B p = 4}, Hess F (pair a b p) = 0 := by
    rintro p ⟨hp,hrp⟩
    have hs : connectedComponentIn (fibre a b B p) p ⊆ B :=
      fun _ hx => (connectedComponentIn_subset (fibre a b B p) p hx).1
    exact hess_zero_of_rank_four (mem_connectedComponentIn (self_mem_fibre hp a b))
      (fun x hx => ha x (hs hx)) (fun x hx => hb x (hs hx)) (hf p hp)
      (on_components (a := a) (b := b) (g := pair a b) (fun _ _ _ _ h => h) p hp)
      (hd p hp) (hu p hp) hrp
  obtain ⟨L,c,hL⟩ := affine_of_dense ho hc
    (fun x hx => (ha x hx).differentiableAt (by decide))
    (fun x hx => (hb x hx).differentiableAt (by decide)) hf
    (D := {p | p ∈ B ∧ arcRank a b B p = 4}) (fun _ hx => hx.1) hr hz
  refine ⟨L e₁,L e₂,c,fun p hp => ?_⟩
  rw [hL p hp,pair,linear_eval]
  ring


end Heat.Flows
