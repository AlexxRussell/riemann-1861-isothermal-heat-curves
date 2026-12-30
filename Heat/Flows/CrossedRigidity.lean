module

public import Heat.Flows.CrossedSplit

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


namespace Crossed
open Heat.Weighted
variable {c : Point} {ρ : ℝ} {θ : Scalar}

def radialHeat (J I : Set ℝ) (L : ℝ → ℝ → ℝ) :=
  ∀ t ∈ I, ∀ s ∈ J, time L t s = radial (fun r => 1/r) (L t) s

theorem rigidity {S : Set Labels} (ho : IsOpen S) (hc : IsConnected S)
    (hi : IsOpen I) (hj : IsConnected I) (hl : Good (proj 0 S) I L)
    (hm : Good (proj 0 S) I M) (he : LawOn S I metric driftField L M)
    (ha : ∀ s ∈ proj 0 S, 0 < s) :
    radialHeat (proj 0 S) I L ∧ ∃ d : ℝ, ∀ t ∈ I, ∀ s ∈ proj 0 S, M t s = d := by
  have h {t s : ℝ} (ht : t ∈ I) (hs : s ∈ proj 0 S) := law_split ho hl hm he ha ht hs
  have hd := proj_open 0 ho
  have hc' := proj_connected 0 hc
  obtain ⟨s,hs⟩ := hc'.nonempty
  obtain ⟨t,ht⟩ := hj.nonempty
  refine ⟨fun _ hv _ hu => (h hv hu).1,M t s,?_⟩
  intro v hv y hy
  have hx (r) (hr : r ∈ I) (z) (hz : z ∈ proj 0 S) := (h hr hz).2.2
  refine (hd.is_const_of_deriv_eq_zero hc'.isPreconnected
    (hm.spatial v hv).differentiableOn (hx v hv) hy hs).trans ?_
  apply constant_on_interval (f := fun r => M r s) hi hj.isPreconnected _ v hv t ht
  intro r hr
  apply (hm.has_time hr hs).congr_deriv
  have hz : deriv (M r) =ᶠ[𝓝 s] fun _ => (0 : ℝ) :=
    (hd.eventually_mem hs).mono (hx r hr)
  rw [(h hr hs).2.1,radial,hz.deriv_eq,hx r hr _ hs]
  simp

lemma law_const {S : Set Labels} (hl : Good (proj 0 S) I L)
    (hh : radialHeat (proj 0 S) I L) (d : ℝ) :
    LawOn S I metric driftField L (fun _ _ => d) := by
  intro t ht q hq
  have hs := mem_proj 0 hq
  rw [reduced (p := q) (M := fun _ _ => d) (hl.spatial _ ht _ hs)
    analyticAt_const,hh t ht _ hs]
  simp [time,radial]

end Crossed
end Transnormal
end Heat.Flows
