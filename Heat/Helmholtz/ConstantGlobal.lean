module

public import Heat.Helmholtz.ConstantSpectrum

@[expose] public section

/-! Restrict a global constant-mode rank-three triple to an ordinary center. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace ConstantMode
open Null (germs)
open Line (evaluate)
open Realize (Send Transfer)
variable {Ω I : Type} {p : Ω → Point} {o : Point}
  {s : I → Batch p} {φ : Transfer s o}
  {f g : Batch p} {u v : germs o} {a b : Scalar} {μ ν σ c : ℝ}

variable {B₀ : Set Point} {x : Point} {z : Scalar}

lemma plane_of_three (hr : pairRank B₀ a b = 3) (hx : x ∈ B₀) :
    Helmholtz.volume a b x = 0 := by
  by_contra hp
  have hv : HasNonzero B₀ (Helmholtz.volume a b) := ⟨x,hx,hp⟩
  rw [pairRank,ite_eq_left hv] at hr
  contradiction

lemma generic_wedge (ho : IsOpen B₀) (hc : IsPreconnected B₀)
    (ht : Triple B₀ a b z μ ν σ) (hr : pairRank B₀ a b = 3) :
    Generic B₀ (fun y => wedge a b y ≠ 0) := by
  have hw : HasNonzero B₀ (wedge a b) := by
    by_contra h
    rw [pairRank,ite_eq_right (show ¬ HasNonzero B₀ (Helmholtz.volume a b) from
      fun ⟨_,hy,hn⟩ => hn (plane_of_three hr hy)),ite_eq_right h] at hr
    split at hr <;> contradiction
  exact generic_nonzero ho hc (fun y hy =>
    anaWedge (Reg.eigen_analytic ho ht.first y hy) (Reg.eigen_analytic ho ht.second y hy)) hw

lemma of_global (ho : IsOpen B₀) (ht : Triple B₀ a b z μ ν σ)
    (hr : pairRank B₀ a b = 3) (hz : ∀ y ∈ B₀, z y = c)
    (hx : x ∈ B₀) (hw : wedge a b x ≠ 0)
    (ha : AnalyticAt ℝ a x) (hb : AnalyticAt ℝ b x) :
    Pair μ ν σ c (Null.atPoint ha) (Null.atPoint hb) := by
  obtain ⟨⟨k,hk,hc⟩,h⟩ := constant_mode ht ho ⟨x,hx⟩ ⟨c,hz⟩
  rw [←hk x hx,hz x hx] at hc
  refine ⟨ht.distinct,hc,Line.eigen_of ha ?_,Line.eigen_of hb ?_,?_,
    (guard_at ha hb).mpr ⟨h _ hx,hw⟩⟩
  · exact (ho.eventually_mem hx).mono ht.first.2
  · exact (ho.eventually_mem hx).mono ht.second.2
  rw [volume_at,Null.zero_iff]
  exact (ho.eventually_mem hx).mono fun _ hy => plane_of_three hr hy

end ConstantMode

end Heat.Helmholtz.Rational
