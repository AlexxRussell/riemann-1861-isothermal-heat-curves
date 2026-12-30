module

public import Heat.Helmholtz.StiffGuard

@[expose] public section

/-! A local analytic profile follows from the transferred gradient relation. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

open Ray (cart atCart)
variable {D : Bundle p} {z : ComplexBatch p} {b : Bool}

open Realize (Send Transfer)
variable {φ : Transfer s o} {T : Slot → germs o} {y : Slot → ℝ}

open Null (atPoint)
open Fiber.Envelope (shear_ana)
open Metric (ball)
variable {a b' c l : Scalar} {S : Cylinder.Spec} {G : ℝ → ℝ} {U : Set Point} {ε : ℝ}


lemma restrict_triple {B : Set Point} {μ ν σ : ℝ}
    (h : Triple B a b' c μ ν σ) (he : U ⊆ B) : Triple U a b' c μ ν σ :=
  ⟨h.distinct,⟨h.first.1.mono he,fun _ hx => h.first.2 _ (he hx)⟩,
    ⟨h.second.1.mono he,fun _ hx => h.second.2 _ (he hx)⟩,
    ⟨h.third.1.mono he,fun _ hx => h.third.2 _ (he hx)⟩,fun _ hx => h.rank _ (he hx)⟩

lemma tangent_zero {r t : Scalar} (hr : AnalyticAt ℝ r o) (ht : AnalyticAt ℝ t o)
    (he : ∀ i, Line.grad (Null.atPoint ht) i = F * Line.grad (Null.atPoint hr) i) :
    ∀ᶠ x in 𝓝 o, tangent r t x = 0 := by
  have he' : Line.grad (Null.atPoint ht) = F • Line.grad (Null.atPoint hr) := funext he
  have hz : Line.grad (Null.atPoint hr) ⨯₃ Line.grad (Null.atPoint ht) = 0 := by
    rw [he',map_smul,cross_self,smul_zero]
  rw [Line.grad_at,Line.grad_at,Line.cross_pack] at hz
  have hs : ∀ i, ∀ᶠ x in 𝓝 o, tangent r t x i = 0 :=
    fun i => (Null.zero_iff _).mp (congrFun hz i)
  exact (Filter.eventually_all.mpr hs).mono fun _ h => funext h

lemma local_region (ha : AnalyticAt ℝ a o) (hb : AnalyticAt ℝ b' o)
    (hε : 0 < ε) (h : Triple (Metric.ball o ε) a b' c S.μ S.ν S.σ)
    (ho : Ray.Ordinary a b' c o)
    (he : ∀ᶠ x in 𝓝 o, tangent (Fiber.Envelope.shear a b' S.k)
      (Fiber.Envelope.shear c b' (-S.d)) x = 0) :
    ∃ U G, o ∈ U ∧ Cylinder.Region S U U a b' c G := by
  have hreg := (anaTangent ha hb).continuousAt.eventually_ne ho.1
  have hU : ∀ᶠ x in 𝓝 o, x ∈ Metric.ball o ε := Metric.ball_mem_nhds o hε
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hU.and (he.and hreg))
  have hu := Metric.isOpen_ball (x:=o) (ε:=δ)
  have hc := (convex_ball o δ).isPreconnected
  have hx := Metric.mem_ball_self (x:=o) hδ
  have ht := restrict_triple h (U:=Metric.ball o δ) (fun _ hy => (hd hy).1)
  have hr : ∀ x ∈ Metric.ball o δ, regular a b' x := fun _ hy => (hd hy).2.2
  have hk : Fiber.Envelope.Coefficient (Metric.ball o δ) a b' c S.k S.d := fun _ hy => (hd hy).2.1
  obtain ⟨G,hG⟩ := Cylinder.regions (s:=S) ht hu hk _ hu hc Subset.rfl hr
  exact ⟨_,G,hx,ht,hu,hc,regular_varies hu hx ho.2.2.1,Cylinder.active_swap
    ⟨o,hx,ho.2.2.1⟩,hu,Subset.rfl,hr,hG⟩

end Stiff

end Heat.Helmholtz.Rational
