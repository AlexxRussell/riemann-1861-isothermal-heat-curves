module

public import Heat.Flows.AvoidBad

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Avoid
open TopologicalSpace

variable {V : Type} [AddCommGroup V] [Module ℝ V] {ι : Type} {k : ℕ}

variable {d : ℕ} {P : Signal V ι d} {b : Space d → ι → ℝ} {K : Set (Space d)}
    {a : Fin k → ι} {J : Space k →ₗ[ℝ] V} {x : Space d}


def good (P : Signal V ι d) (b : Space d → ι → ℝ) (K : Set (Space d)) : Set V :=
  {u | ∀ x ∈ K, P x u + b x ≠ 0}

def joint [TopologicalSpace V] (P : Signal V ι d) (x : Space d) :=
  ∀ u i, ContinuousAt (fun z : V × Space d => P z.2 z.1 i) (u,x)

variable [TopologicalSpace V]

theorem good_open (hc : IsCompact K) (hj : ∀ x ∈ K, joint P x)
    (hb : ∀ x ∈ K, offset b x) : IsOpen (good P b K) := by
  apply isOpen_iff_mem_nhds.mpr
  intro u hu
  apply hc.eventually_forall_of_forall_eventually (P := fun v x => P x v + b x ≠ 0)
  intro x hx
  have hh : ContinuousAt (fun z : V × Space d => P z.2 z.1 + b z.2) (u,x) := by
    apply continuousAt_pi.mpr
    exact fun i => (hj _ hx u i).add ((hb _ hx i).continuousAt.comp (f := Prod.snd) (x := (u,x)) continuousAt_snd)
  exact hh.eventually_ne (hu _ hx)

variable [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]

lemma dense_one (hi : ∀ x ∈ K, (square P a J x).IsInvertible)
    (hp : ∀ x ∈ K, smooth P x) (hb : ∀ x ∈ K, offset b x) (hd : dimH K < k) :
    Dense (good P b K) := by
  intro u
  apply mem_closure_iff_nhds.mpr
  intro W hW
  have hg : Continuous (fun v => u + J v) :=
    continuous_const.add J.continuous_of_finiteDimensional
  have hh : W ∈ 𝓝 (u+J 0) := by simpa using hW
  obtain ⟨v,hv,hv'⟩ := mem_closure_iff_nhds.mp (choices hi hp hb hd u 0) _
    (hg.continuousAt.preimage_mem_nhds hh)
  exact ⟨u+J v,hv,fun x hx he => hv' ⟨x,hx,determined (hi _ hx) _ _ he⟩⟩

end Avoid
end Heat.Flows
