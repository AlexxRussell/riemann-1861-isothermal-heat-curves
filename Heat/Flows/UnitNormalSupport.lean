module

public import Heat.Flows.UnitNormalRigidity
public import Heat.Helmholtz.PairNormal
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace Moving
variable {K : Type*} [Field K]
open Speed

open Focal

namespace Spatial
open Heat.Helmholtz

variable {B : Set Point} {r s : Scalar} {x y : Point} {A : Support}

/-- The first label is an analytic relabelling of signed height, distance
to a point, or distance to a line. In particular the corresponding
level sets agree on the entire domain. -/
structure Form (B : Set Point) (r : Scalar) (A : Support) (F : ℝ → ℝ) :
    Prop extends DistanceLabel B A 0 where
  analytic : AnalyticOnNhd ℝ F (A.dist 0 '' B)
  represents : EqOn r (F ∘ A.dist 0) B
  derivative : ∀ t ∈ A.dist 0 '' B, deriv F t ≠ 0
  injective : InjOn F (A.dist 0 '' B)

lemma injective {F : ℝ → ℝ} {J : Set ℝ} (hc : IsPreconnected J)
    (ha : AnalyticOnNhd ℝ F J) (hd : ∀ t ∈ J, deriv F t ≠ 0) : InjOn F J := by
  have h (u v) (hu : u ∈ J) (hv : v ∈ J) (hlt : u < v) (he : F u = F v) : False := by
    have hs : Icc u v ⊆ J := hc.ordConnected.out hu hv
    obtain ⟨w,hw,h₀⟩ := exists_deriv_eq_zero hlt (ha.continuousOn.mono hs) he
    exact hd w (hs (Ioo_subset_Icc_self hw)) h₀
  intro u hu v hv he
  rcases lt_trichotomy u v with hl|hl|hl
  · exact (h u v hu hv hl he).elim
  · exact hl
  · exact (h v u hv hu hl he.symm).elim

lemma support (ho : IsOpen B) (hc : IsPreconnected B)
    (hr : AnalyticOnNhd ℝ r B) (hn : ∀ y ∈ B, gradient r y ≠ 0) (hx : x ∈ B)
    (hs : Sheet r x) : ∃ A : Support, DistanceLabel B A 0 ∧ ∀ z ∈ B, A.aligns r z := by
  obtain ⟨y,hy,_,A,hA,he⟩ := hs.standard_germ ho hx
  have ha : ∀ z ∈ B, A.aligns r z := by
    apply A.extend hc hy hr
    filter_upwards [he] with z hz
    obtain ⟨k,hk⟩ := hz
    rw [Support.aligns,hk,map_smul,cross_self,smul_zero]
  refine ⟨A,⟨hA,?_⟩,ha⟩
  intro z hz h₀
  exact hn _ hz (Support.critical hA (hr z hz) ((ho.eventually_mem hz).mono ha) h₀)

end Spatial

end Moving
end Heat.Flows
