module

public import Heat.Flows.CircularSecond

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Transnormal
open Quadratic Thermal Bivariate Split FiniteHeat Heat.Helmholtz
open scoped ContDiff

variable {B U : Set Point} {a b f : Scalar} {x : Point} {I J : Set ℝ} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {A : Labels → Point} {W : Labels → Labels}
    {p : Labels} {F : Labels → ℝ} {t s : ℝ} {L M : ℝ → ℝ → ℝ}

namespace Circular
open Heat.Weighted Surface
variable {k l : ℝ} {C D : Labels → ℝ} {c d : ℝ → ℝ} {y : Point}

/-- The cylinder is entirely to one side of the polar singularity.
No branch of the angle is needed for the two directional equations. -/
structure Patch (B : Set Point) (b : Scalar) : Prop extends Frame B r b (fun s => 1/s) where
  positive : ∀ y ∈ B, 0 < r y

lemma Patch.flat (h : Patch B b) (hx : x ∈ B) (hk : 0 < k) (hy : move k x ∈ B) :
    HasDerivAt (fun t => b (move t x)) 0 k := by
  have hb := (h.second _ hy).differentiableAt
  refine (hb.hasFDerivAt.comp_hasDerivAt k (derivative x k)).congr_deriv ?_
  rw [normal hk (h.positive _ hx),map_smul,derivative_dot hb,dotProduct_comm,h.perpendicular _ hy,
    smul_zero]

lemma joint (x : Point) : ContinuousAt (fun p : ℝ × Point => move p.1 p.2) (1,x) := by
  unfold move weights
  fun_prop

lemma Patch.orbit (h : Patch B b) (hx : x ∈ B) :
    ∃ J : Set ℝ, IsOpen J ∧ 1 ∈ J ∧ J ⊆ Ioi 0 ∧
      ∃ U : Set Point, IsOpen U ∧ x ∈ U ∧ U ⊆ B ∧ ∀ k ∈ J, ∀ y ∈ U, move k y ∈ B ∧
        b y = b (move k y) ∧ axial b y = axial b (move k y) ∧ circle b y = circle b (move k y) := by
  have he : ∀ᶠ p : ℝ × Point in 𝓝 (1,x), move p.1 p.2 ∈ B ∧ 0 < p.1 :=
    ((joint x).eventually (h.dom.eventually_mem (by simpa [at_one] using hx : move 1 x ∈ B))).and
      (continuousAt_fst.eventually (Ioi_mem_nhds zero_lt_one))
  obtain ⟨J,hJ,U,hU,hw⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp hJ
  obtain ⟨ε,hε,ht⟩ := Metric.mem_nhds_iff.mp hU
  let K := Metric.ball (1:ℝ) δ
  let V := Metric.ball x ε
  have h₁ : (1:ℝ) ∈ K := Metric.mem_ball_self hδ
  have h₂ : x ∈ V := Metric.mem_ball_self hε
  have hm (t) (ht' : t ∈ K) (y) (hy : y ∈ V) : move t y ∈ B ∧ 0 < t :=
    hw (show (t,y) ∈ J ×ˢ U from ⟨hs ht',ht hy⟩)
  have hv : V ⊆ B := fun y hy => by simpa [at_one] using (hm _ h₁ y hy).1
  have hg (t) (ht' : t ∈ K) (y) (hy : y ∈ V) : b y = b (move t y) := by
    have hh := constant_on_interval (f := fun s => b (move s y)) Metric.isOpen_ball
      (convex_ball _ _).isPreconnected
      (fun s hh => h.flat (hv hy) (hm s hh y hy).2 (hm s hh y hy).1) _ h₁ _ ht'
    rwa [at_one] at hh
  refine ⟨K,Metric.isOpen_ball,h₁,fun _ hk => (hm _ hk x h₂).2,V,Metric.isOpen_ball,h₂,hv,?_⟩
  intro t ht' y hy
  obtain ⟨hb,hp⟩ := hm t ht' y hy
  exact ⟨hb,invariant hp (h.second _ hb) (Set.EqOn.eventuallyEq_of_mem
    (hg t ht') (Metric.isOpen_ball.mem_nhds hy))⟩

end Circular
end Transnormal
end Heat.Flows
