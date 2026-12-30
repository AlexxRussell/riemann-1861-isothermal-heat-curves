module

public import Heat.Helmholtz.JetCoverage

@[expose] public section

/-! Generic finite determination of fixed-direction Helmholtz triples on the full connected domain. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Cylinder (Spec Data)
variable {s : Spec} {p : Point} {r t : Scalar} {G H : ℝ → ℝ} {U B : Set Point}


variable {a b c : Scalar} {μ ν σ : ℝ}

open Fiber.Envelope (shear)
open Cylinder (Sheared Charts)

def Controls (B : Set Point) (s : Spec) (a b c : Scalar) (x : Point) :=
  let r := shear a b s.k
  ∃ (G : ℝ → ℝ) (I : Cell) (ha : Chart s a b c r G x),
    I.Valid ha.solution.field ∧
    ∀ (d e f t : Scalar) (H : ℝ → ℝ), Triple B d e f s.μ s.ν s.σ →
      ∀ hb : Chart s d e f t H x, I.Valid hb.solution.field → Agree r t G H x →
        EqOn d a B ∧ EqOn e b B ∧ EqOn f c B

theorem generic_control (ho : IsOpen B) (hc : IsPreconnected B)
    (h : Triple B a b c s.μ s.ν s.σ) (hp : Active B a b) (hs : s.Refined B a b c) :
    Generic B (Controls B s a b c) := by
  obtain ⟨U,hu,he,hd,hr⟩ := generic_pair h ho hc hp
  apply restrict_generic he hd
  apply generic_of_regions hu
  rintro V hv ⟨x,hx⟩ hV
  obtain ⟨δ,hδ,hm⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds hx)
  obtain ⟨G,_,hg⟩ := hs _ Metric.isOpen_ball (convex_ball x δ).isPreconnected
    (hm.trans (hV.trans he)) (fun _ hy => (hr _ (hV (hm hy))).1)
  obtain ⟨W,hw,hW,hD,hh⟩ := chart_coverage hg
  obtain ⟨y,_,hy⟩ := mem_closure_iff.mp (hD (Metric.mem_ball_self hδ)) univ isOpen_univ
    (mem_univ x)
  refine ⟨W,hw,⟨y,hy⟩,hW.trans hm,?_⟩
  intro z hz
  obtain ⟨h₁,I,hI⟩ := hh z hz
  exact ⟨G,I,h₁,hI,fun _ _ _ _ _ ht h₂ hJ hj =>
    global_cell ho hc (he (hV (hm (hW hz)))) h ht h₁ h₂ hI hJ hj⟩

def Determined (B : Set Point) (a b c : Scalar) (μ ν σ : ℝ) :=
  ∃! p : ℝ × ℝ,
    let s : Spec := ⟨μ,ν,σ,p.1,p.2⟩
    Charts B a b c s ∧ Generic B (Controls B s a b c) ∧ Generic B (Controls B s.flip c b a)

lemma upgrade (ho : IsOpen B) (hc : IsPreconnected B) (h : Triple B a b c μ ν σ)
    (hp : Active B a b) (ht : Active B c b) (he : Sheared B a b c μ ν σ) :
    Determined B a b c μ ν σ := by
  obtain ⟨p,hp',hu⟩ := he
  exact ⟨p,⟨hp',generic_control ho hc h hp hp'.primary,
    generic_control ho hc (swapTriple (rotateTriple h)) ht hp'.dual⟩,fun q hq => hu q hq.1⟩

theorem fixed_global (h : Triple B a b c μ ν σ) (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : RankCase B a b c 3) (hf : Fiber.Singular.FixedNormal B a b)
    (hz : ∀ y ∈ B, Bivariate.discriminant (wedge a b y) = 0) :
    Determined B a b c μ ν σ ∨ Determined B b a c ν μ σ := by
  rcases Cylinder.forward h ho hc hr hf hz with he|he
  · exact Or.inl (upgrade ho hc h hr.2.1.1 (Cylinder.active_swap hr.2.1.2.1) he)
  exact Or.inr (upgrade ho hc (swapTriple h) (Cylinder.active_swap hr.2.1.1) hr.2.1.2.2 he)

end Heat.Helmholtz.ScalarJet
