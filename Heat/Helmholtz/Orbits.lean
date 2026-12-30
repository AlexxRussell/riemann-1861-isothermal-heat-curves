module

public import Heat.Helmholtz.Screw

@[expose] public section

/-! The rotation terms are Rodrigues' formula. The orbit test compares
points inside one connected piece of an orbit, allowing domains with cut orbits. -/

noncomputable section
namespace Heat.Helmholtz
open Flows Real Matrix Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Generator

variable {B : Set Point} {x : Point} {g : Generator} {f : Scalar}

def orbit : Generator → Point → ℝ → Point
  | .translation d, x, t => x + t • d
  | .screw o w q, x, t =>
    x + t • (q • w) + sin t • (w ⨯₃ (x-o)) +
      (1-cos t) • (w ⨯₃ (w ⨯₃ (x-o)))

@[simp] lemma orbit_zero (g : Generator) (x : Point) : g.orbit x 0 = x := by
  cases g <;> simp [orbit]

lemma angular_triple (w v : Point) (hu : w ⬝ᵥ w = 1) :
    w ⨯₃ (w ⨯₃ (w ⨯₃ v)) = -(w ⨯₃ v) := by
  rw [cross_cross_eq_smul_sub_smul',hu,dot_self_cross,zero_smul,one_smul,zero_sub]

lemma Admissible.path (h : g.Admissible B) (x : Point) (t : ℝ) :
    HasDerivAt (g.orbit x) (g.velocity (g.orbit x t)) t := by
  cases g with
  | translation d =>
    rw [translation_velocity]
    have he := ((hasDerivAt_id' t).smul_const d).const_add x
    rw [one_smul] at he
    exact he
  | screw o w q =>
    have he := ((((hasDerivAt_id' t).smul_const (q • w)).const_add x).add
      ((hasDerivAt_sin t).smul_const (w ⨯₃ (x-o)))).add
      (((hasDerivAt_cos t).const_sub 1).smul_const (w ⨯₃ (w ⨯₃ (x-o))))
    apply he.congr_deriv
    rw [one_smul,neg_neg,screw_velocity,orbit]
    have hh (u v z : Point) : x + u + v + z - o = (x-o) + u + v + z := by abel
    rw [hh,map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul,cross_self,
      smul_zero,smul_zero,add_zero,angular_triple _ _ h.1,smul_neg,sub_smul,one_smul]
    abel

def Invariant (B : Set Point) (g : Generator) (f : Scalar) : Prop :=
  ∀ x ∈ B, ∀ I : Set ℝ, IsOpen I → IsPreconnected I → 0 ∈ I → MapsTo (g.orbit x) I B →
    ∀ t ∈ I, f (g.orbit x t) = f x

lemma Admissible.scalar (h : g.Admissible B) (hf : AnalyticOnNhd ℝ f B)
    (x : Point) (t : ℝ) (ht : g.orbit x t ∈ B) :
    HasDerivAt (f ∘ g.orbit x) (g.velocity (g.orbit x t) ⬝ᵥ gradient f (g.orbit x t)) t := by
  apply ((hf _ ht).differentiableAt.hasFDerivAt.comp_hasDerivAt t (h.path x t)).congr_deriv
  rw [dotProduct_comm]
  exact D_grad _ (hf _ ht)

theorem invariant_iff (h : g.Admissible B) (ho : IsOpen B) (hf : AnalyticOnNhd ℝ f B) :
    g.Invariant B f ↔ Kills B g.linear g.angular f := by
  constructor
  · intro hi x hx
    have hc := (h.path x 0).continuousAt
    have he : g.orbit x 0 ∈ B := by simpa using hx
    obtain ⟨r,hr,hm⟩ := Metric.mem_nhds_iff.mp (hc.preimage_mem_nhds (ho.mem_nhds he))
    have hs := hi x hx (Metric.ball (0:ℝ) r) Metric.isOpen_ball
      (convex_ball _ _).isPreconnected (Metric.mem_ball_self hr) hm
    have hh : f ∘ g.orbit x =ᶠ[𝓝 0] fun _ => f x := (Metric.eventually_nhds_iff_ball.mpr ⟨r,hr,hs⟩)
    have hn := (h.scalar hf x 0 he).unique ((hasDerivAt_const 0 (f x)).congr_of_eventuallyEq hh)
    rw [orbit_zero] at hn
    exact hn
  intro hk x _ I hi hc h0 hm t ht
  have hd (s) (hs : s ∈ I) : HasDerivAt (f ∘ g.orbit x) 0 s :=
    (h.scalar hf _ s (hm hs)).congr_deriv (hk _ (hm hs))
  simpa using constant_on_interval hi hc hd t ht 0 h0

end Generator

variable {a b c : Scalar} {B : Set Point} {μ₁ μ₂ μ₃ : ℝ}

theorem orbit_iff_one (h : Triple B a b c μ₁ μ₂ μ₃) (ho : IsOpen B)
    (hc : IsPreconnected B) (hn : B.Nonempty) :
    (∃ g : Generator, g.Admissible B ∧ g.Invariant B a ∧ g.Invariant B b ∧ g.Invariant B c) ↔
      genericRank B a b c = 1 := by
  rw [← nonvanishing_iff_one h ho hc hn]
  have ih (g : Generator) (hg : g.Admissible B) :
      (g.Invariant B a ∧ g.Invariant B b ∧ g.Invariant B c) ↔
      (Kills B g.linear g.angular a ∧ Kills B g.linear g.angular b ∧ Kills B g.linear g.angular c) := by
    rw [Generator.invariant_iff hg ho (Reg.eigen_analytic ho h.first),
      Generator.invariant_iff hg ho (Reg.eigen_analytic ho h.second),
      Generator.invariant_iff hg ho (Reg.eigen_analytic ho h.third)]
  constructor
  · rintro ⟨g,hg,hk⟩
    exact ⟨g.linear,g.angular,fun _ hx => hg.free hx,(ih g hg).mp hk⟩
  rintro ⟨d,w,hm,h₁,h₂,h₃⟩
  obtain ⟨g,hg,s,_,he⟩ := Generator.of_motion hm hn
  have aux {f : Scalar} (hf : Kills B d w f) : Kills B g.linear g.angular f := by
    intro x hx
    change g.velocity x ⬝ᵥ _ = 0
    rw [he,smul_dotProduct,hf x hx,smul_zero]
  exact ⟨g,hg,(ih g hg).mpr ⟨aux h₁,aux h₂,aux h₃⟩⟩

end Heat.Helmholtz
