module

public import Heat.Flows.TranslationPlaneForm
public import Heat.Flows.UnitNormalSnapshot
public import Heat.Flows.SnapshotCyclicMark

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology

namespace TranslationODE
open Speed

variable {K : Type*} [Field K]
variable {r a b f g : K}

namespace Spatial
open Heat.Helmholtz FiniteHeat
open Heat.Helmholtz.Null (Frac germ germ_zero germ_eq)
open Moving.Spatial (space)
variable {B U : Set Point} {r s f g : Scalar} {o x : Point} {I : Set ℝ} {u : ℝ → Scalar}

lemma marked (hm : Snapshot.Marked B r s o) :
    ∃ U ⊆ B, IsOpen U ∧ o ∈ U ∧ ∃ f, stable U (arcs U r s) f ∧ regular f (laplacian f) o := by
  obtain ⟨U,hs,ho,_,hx,d,_,c,hd,H,q⟩ := hm
  let f : Scalar := fun y => H y ⟨0,by omega⟩
  have he : Cyclic.first c hd H 0 = f := by
    funext x
    rw [Cyclic.first,Snapshot.evolve_zero]
  have hh := q.heat.slice ho isOpen_univ (mem_univ 0)
  rw [he] at hh
  refine ⟨U,hs,ho,hx,f,hh,?_⟩
  have he' : laplacian f =ᶠ[𝓝 o] (fun y => H y ⟨1,by omega⟩) := by
    filter_upwards [ho.eventually_mem hx] with y hy
    rw [show laplacian f y = _ from q.equation y hy ⟨0,by omega⟩]
    change (if h : 0+1 < d then H y ⟨0+1,h⟩ else ∑ j, c j * H y j) = _
    rw [dite_eq_left (by omega)]
  rw [regular,grad_congr he']
  exact q.independent

lemma witness (hf : AnalyticAt ℝ f o) (hg : AnalyticAt ℝ g o) (hr : regular f g o) :
    ∃ v : Frac o, Null.T (germ hf) (germ hg) v ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hr
  let b : Scalar := fun y => y i
  have hb : AnalyticAt ℝ b o := (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).analyticAt _
  refine ⟨germ hb,?_⟩
  rw [Null.tangent_germ]
  apply Null.germ_ne
  change fderiv ℝ (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ) o
    (Heat.Helmholtz.tangent f g o) ≠ 0
  rw [ContinuousLinearMap.fderiv]
  exact hi

end Spatial

end TranslationODE
end Heat.Flows
