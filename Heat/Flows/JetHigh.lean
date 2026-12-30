module

public import Heat.Flows.JetLocalChart
public import Heat.Flows.AvoidHigh

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace JetSpace
open Thermal FiniteHeat Snapshot TopologicalSpace

variable {B : Set Point} {I : Set ℝ} {E : Point → Point → Prop} {u : ℝ → Scalar}
    {x : Point} {t : ℝ} {ho : IsOpen B} {hi : IsOpen I}

open Avoid

variable {a b : Scalar} {p v : Point} {d k : ℕ}


theorem local_high (h : Chart B a b) (hi : IsOpen I) (hp : p ∈ B)
    (hv : Fixed.direction a b p v) (hr : ¬Fixed.small B (fibres a b) I p v 3) :
    ∃ S : Piece B I a b, ∀ᶠ y : Point × Point in 𝓝 (p,v), S.sees y.1 y.2 := by
  obtain ⟨L,D,z,⟨ht,c,hc,hq⟩,hg,hw⟩ := local_chart h hp hv
  let P := moves h.dom hi (fibres a b) L D
  have hm := hg.self_of_nhds
  have hs : Avoid.smooth P z := moves_smooth h.dom hi _ hm.loc hm.position hm.vector
  have he : high (LinearMap.range (P z)) 4 := by
    unfold P moves
    rw [probe_range h.dom hi _ hm.loc,Fixed.projective h hp
      ⟨hm.loc,congrFun ht 0,congrFun ht 1⟩ hc hq]
    exact fun ⟨hf,hl⟩ => hr ⟨hf,by omega⟩
  obtain ⟨K,hn,hsub,hk⟩ := local_compact_nhds (hg.and (persists hs he))
  have hdim : dimH K < 4 := by
    apply (dimH_mono (subset_univ K)).trans_lt
    rw [Real.dimH_univ_eq_finrank,show Module.finrank ℝ Point = 3 from Module.finrank_fin_fun ℝ]
    norm_num
  let S : Piece B I a b := ⟨3,4,K,hk,hdim,L,D,
    fun _ h => (hsub h).1.loc,fun _ h => (hsub h).1.genuine,
    fun _ h => (hsub h).1.position,fun _ h => (hsub h).1.vector,
    fun w h => by
      have h₁ : high (LinearMap.range (P w)) 4 := (hsub h).2
      unfold P moves at h₁
      rw [probe_range _ _ _ (hsub h).1.loc] at h₁
      exact h₁⟩
  exact ⟨S,hw K hn⟩

end JetSpace
end Heat.Flows
