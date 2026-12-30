module

public import Heat.Flows.HolSection

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Hol
open Quadratic Split Bivariate
open scoped ContDiff

abbrev Space := ℝ × Labels
abbrev Form := Space → Space →L[ℝ] ℝ
variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {r s : ℝ} {d : Point} {A : Labels → Point}
    {t : ℝ} {x y : Point} {D : Form} {z : Labels} {U : Set Labels} {F : Profile}


def project (a b : Scalar) (v : ℝ × Point) : Space := (v.1,pair a b v.2)
def path (t : ℝ) (x y : Point) (u : ℝ) := (t,chord x y u)

lemma project_smooth (h : Model a b r s d A) (p : ℝ × Point) :
    ContDiffAt ℝ 2 (project a b) p := by
  have ha : ContDiffAt ℝ 2 (pair a b) p.2 :=
    (pair_analytic (B := univ) h _ (mem_univ _)).contDiffAt
  exact contDiffAt_fst.prodMk (ha.comp p contDiffAt_snd)

lemma project_image (a b : Scalar) (I : Set ℝ) (B : Set Point) :
    project a b '' (I ×ˢ B) = I ×ˢ (pair a b '' B) := by
  ext v
  constructor
  · rintro ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩
    exact ⟨ht,mem_image_of_mem _ hx⟩
  rintro ⟨ht,x,hx,he⟩
  exact ⟨(v.1,x),⟨ht,hx⟩,Prod.ext rfl he⟩

lemma descent (h : Model a b r s d A) (hc : Convex ℝ B)
    {g : ℝ × Point → ℝ}
    (hg : ∀ p ∈ I ×ˢ B, HasFDerivAt g (back (project a b) D p) p)
    (ht : t ∈ I) (hx : x ∈ B) (hy : y ∈ B) (he : pair a b x = pair a b y) :
    g (t,x) = g (t,y) := by
  have hd (x y) : Differentiable ℝ (path t x y) :=
    fun u => (differentiableAt_const t).prodMk (chord_analytic x y u).differentiableAt
  have hp (x y) (u : ℝ) : DifferentiableAt ℝ (project a b) (path t x y u) :=
    (project_smooth h _).differentiableAt (by norm_num)
  have E : project a b ∘ path t x y = project a b ∘ path t y x := by
    obtain ⟨ha,hb⟩ := pair_eq_iff.mp he
    exact funext fun u => Prod.ext rfl (pair_eq_iff.mpr
      ⟨chord_same h.first ha u,chord_same h.second hb u⟩)
  have hh := same_endpoints (φ := project a b) (D := D) (σ := path t x y) (τ := path t y x)
    (g := g) (fun _ hu => hg _ ⟨ht,in_chord hc hx hy hu⟩)
    (fun _ hu => hg _ ⟨ht,in_chord hc hy hx hu⟩)
    (fun _ _ => hp _ _ _) (fun _ _ => hp _ _ _) (hd _ _) (hd _ _) E
      (Prod.ext rfl (chord_mid x y))
  simpa [path,chord] using hh

end Hol
end Heat.Flows
