module

public import Heat.Helmholtz.ReducedDomain

@[expose] public section

/-! Exact reduced-state realization on a ball with rank two and the prescribed zero, constant or dependent mode. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Reduced
open Realize
open Null (germs)
open Line (evaluate)
open Recovery (ChartType Slots Indices)
variable {Ω I : Type*} {p : Ω → Point} {o : Point} {K J : Type}
  {s : I → Batch p} {φ : Transfer s o}
variable {A B C : Scalar} {μ ν σ : ℝ} {k : ChartType} {b : Kind} {l : Fin 4}
  {P : Recovery.Cover k A B C μ ν σ o}

variable {y : Slot b → ℝ} {t : Slot b → germs o}

def Local (k : ChartType) {b : Kind} (y : Slot b → ℝ) (o : Point) (t : Slot b → germs o) :=
  ∃ A B C, ∃ P : Recovery.Cover k A B C (rate (fill y) 0) (rate (fill y) 1)
    (rate (fill y) 2) o, (record P).entries ∘ keep b = t ∧ ∃ ε > 0,
      Triple (Metric.ball o ε) A B C (rate (fill y) 0) (rate (fill y) 1) (rate (fill y) 2) ∧
      pairRank (Metric.ball o ε) A B = 2 ∧ On k A B C (Metric.ball o ε) b

lemma local_iff (hd : Realize.Distinct (fill y)) : Local k y o t ↔ Genuine k y o t := by
  constructor
  · rintro ⟨A,B,C,P,hp,ε,hε,h,_,hz⟩
    have hg := (on_iff Metric.isOpen_ball (convex_ball _ _).isPreconnected
      (Metric.mem_ball_self hε) h k b).mp hz
    exact ⟨A,B,C,P,(flag_iff P b).mpr hg,hp⟩
  rintro ⟨A,B,C,P,hf,hp⟩
  obtain ⟨ε,hε,h,hr⟩ := Realize.ball P hd
  exact ⟨A,B,C,P,hp,ε,hε,h,hr,(on_iff Metric.isOpen_ball (convex_ball _ _).isPreconnected
    (Metric.mem_ball_self hε) h k b).mpr ((flag_iff P b).mp hf)⟩

structure Verified (k : ChartType) (l : Fin 4) {b : Kind} (L : SystemN (Slot b))
    (Q : Finset (Poly (Slot b))) : Prop where
  field : Graph L (atlas k l b)
  member : ∀ R : Record k, Test R.cover.model l →
    Occurs k R.first R.second R.third R.point b → Accepted L Q (values R ∘ keep b)
  realize : ∀ o y, Realize.Distinct (fill y) → (Accepted L Q y ↔ ∃! t : Slot b → germs o,
    Solution L o y t ∧ Preserves L (atlas k l b) t ∧ Local k y o t)

theorem verified (k l b) : ∃ L : SystemN (Slot b), ∃ Q, Verified k l L Q := by
  obtain ⟨L,Q,hg,hv,hr⟩ := finite k l b
  refine ⟨L,Q,hg,fun R ht ho => hv R ht ((flag_iff R.cover b).mpr ho),fun o y hd => ?_⟩
  simp only [local_iff hd]
  exact hr o y

end Reduced

end Heat.Helmholtz.Rational
