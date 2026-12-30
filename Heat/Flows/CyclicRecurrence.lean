module

public import Heat.Flows.CyclicChoice

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Cyclic
open Snapshot FiniteHeat

variable {n d : ℕ} {G : Coeff n →ₗ[ℝ] Point} {A : Coeff n →L[ℝ] Coeff n}
    {v : Coeff n} {x : Point} {E : Point → Point → Prop} {B : Set Point}
    {ho : IsOpen B} {I : Set ℝ} {a b : Scalar} {u : ℝ → Scalar}


def Recurs (A : Coeff n →L[ℝ] Coeff n) (v : Coeff n) (c : Coeff d) : Prop :=
  (A^d) v = ∑ i, c i • (A^i.val) v

lemma recurrence (A : Coeff n →L[ℝ] Coeff n) (v : Coeff n) :
    ∃ d ≤ n, ∃ c : Coeff d, Recurs A v c := by
  obtain ⟨d,hd,h⟩ := stop A v
  have hh : (A^d) v ∈ chain A v d := h (chain_mem _ _ (Nat.lt_succ_self _))
  have he : ((fun i : ℕ => (A^i) v) '' Iio d) =
      Set.range (fun i : Fin d => (A^i.val) v) := by
    ext w
    exact ⟨fun ⟨i,hi,hw⟩ => ⟨⟨i,hi⟩,hw⟩,fun ⟨i,hi⟩ => ⟨i.val,i.isLt,hi⟩⟩
  rw [chain,he,Submodule.mem_span_range_iff_exists_fun] at hh
  obtain ⟨c,hc⟩ := hh
  exact ⟨d,hd,c,hc.symm⟩

lemma lower (h : G v ⨯₃ G (A v) ≠ 0) (c : Coeff d) (he : Recurs A v c) : 2 ≤ d := by
  unfold Recurs at he
  match d with
  | 0 =>
    simp at he
    simp [he] at h
  | 1 =>
    simp at he
    rw [he,map_smul,map_smul,cross_self,smul_zero] at h
    exact False.elim (h rfl)
  | k+2 => omega

theorem selected_cycle (e : core ho E ≃ₗ[ℝ] Coeff n) (hi : IsOpen I) (hj : IsPreconnected I)
    (hx : x ∈ B) (hu : solves B E I u) (hs : Spanning u I x) :
    ∃ v : Coeff n, ∃ d : ℕ, ∃ c : Coeff d, 2 ≤ d ∧ d ≤ n ∧ Recurs (matrix e) v c ∧
      regular (field e v) (field e (matrix e v)) x := by
  obtain ⟨w,hw⟩ := initial e hi hj hx hu hs
  obtain ⟨d,hd,c,hc⟩ := recurrence (matrix e) w
  exact ⟨w,d,c,lower (G := FiniteHeat.grad e hx) hw c hc,hd,hc,hw⟩

end Cyclic
end Heat.Flows
