module

public import Heat.Helmholtz.WitnessGraph

@[expose] public section

/-! Each regular restriction belongs to Class 5. Such Euclidean balls occur in every open set. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

def Five (U : Set Point) (a b c : Scalar) (μ ν σ : ℝ) :=
  Triple U a b c μ ν σ ∧ Belongs U a b c .three

lemma nonconstant (ho : IsOpen U) (h : Active U a b) : ¬ Constant U a := by
  obtain ⟨x,hx,hr⟩ := h
  exact regular_varies ho hx hr

lemma Graph.independent (h : Graph a b c u v μ ν σ) (ha : Present u) (hb : Present v)
    (ho : IsOpen U) (hu : U.Nonempty) (hr : ∀ x ∈ U, regular a b x) :
    IndependentPairs U a b c := by
  obtain ⟨p,hp⟩ := hu
  refine ⟨⟨p,hp,hr _ hp⟩,?_,?_⟩
  · obtain ⟨x,hx,hne⟩ := present ha.analytic ha.nonzero ho ⟨p,hp⟩
    refine ⟨x,hx,?_⟩
    unfold regular
    rw [h.relation,map_add,map_smul,map_smul,cross_self,smul_zero,add_zero]
    exact smul_ne_zero hne (regular_swap (hr _ hx))
  obtain ⟨x,hx,hne⟩ := present hb.analytic hb.nonzero ho ⟨p,hp⟩
  refine ⟨x,hx,regular_swap ?_⟩
  unfold regular
  rw [h.relation,map_add,map_smul,cross_self,smul_zero,zero_add,map_smul]
  exact smul_ne_zero hne (hr _ hx)

theorem Family.iff (h : Family a b c μ ν σ) (ho : IsOpen U) (hc : IsPreconnected U)
    (hu : U.Nonempty) : Five U a b c μ ν σ ↔ ∀ x ∈ U, regular a b x := by
  obtain ⟨u,v,hg,ha,hb⟩ := h.graph
  refine ⟨fun ht => hg.triple_iff.mp ht.1,fun hr => ?_⟩
  have ht := hg.triple_iff.mpr hr
  have hi := hg.independent ha hb ho hu hr
  have hv : Varying U a b c :=
    ⟨nonconstant ho hi.1,nonconstant ho hi.2.1,nonconstant ho hi.2.2⟩
  refine ⟨ht,hv,hi,le_antisymm (nonconstant_bound ht ho hc hv) ?_⟩
  rw [←active_rank ht ho hc hi.1,pairRank,ite_eq_left (h.varies ho hu)]
  split <;> decide

theorem Family.balls (h : Family a b c μ ν σ) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ p R, 0 < R ∧ ball p R ⊆ U ∧ Five (ball p R) a b c μ ν σ := by
  obtain ⟨p,hp,hw⟩ := h.varies ho hu
  have hr : regular a b p := first_regular (wedge_first hw)
  obtain ⟨u,v,hg,_⟩ := h.graph
  have ha := Reg.eigen_analytic isOpen_univ (hg.first.onSet univ)
  have hb := Reg.eigen_analytic isOpen_univ (hg.second.onSet univ)
  have ht : IsOpen {x | regular a b x} :=
    isOpen_iff_mem_nhds.mpr fun x hx =>
      (anaTangent (ha x (mem_univ x)) (hb x (mem_univ x))).continuousAt.eventually_ne hx
  obtain ⟨R,hR,he⟩ := Taylor.room (ho.inter ht) (show p ∈ U ∩ {x | regular a b x} from ⟨hp,hr⟩)
  have hin := he p (mem_ball hR)
  exact ⟨p,R,hR,fun _ hx => (hin hx).1,
    (h.iff (open_ball p R) (preconnected_ball _ _) ⟨p,mem_ball hR⟩).mpr (fun _ hx => (hin hx).2)⟩

end Heat.Helmholtz.Witness
