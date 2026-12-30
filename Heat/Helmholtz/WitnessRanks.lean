module

public import Heat.Helmholtz.WitnessPowerThirdReduced

@[expose] public section

/-! The generic pair rank is defined even for open sets meeting the critical locus. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

lemma Family.rank (h : Family a b c μ ν σ) (ho : IsOpen U) (hu : U.Nonempty) :
    pairRank U a b = 3 := by
  obtain ⟨p,R,hR,_,ht,hv⟩ := h.balls ho hu
  have he := active_rank ht (open_ball p R) (preconnected_ball _ _) hv.2.1.1
  rw [hv.2.2] at he
  have hn : ¬ HasNonzero U (volume a b) := by
    rintro ⟨q,_,hq⟩
    obtain ⟨u,v,hg,_⟩ := h.graph
    have ha := Reg.eigen_analytic isOpen_univ (hg.first.onSet univ)
    have hb := Reg.eigen_analytic isOpen_univ (hg.second.onSet univ)
    have hv := present (fun x => anaVolume (ha _ (mem_univ x)) (hb _ (mem_univ x))) ⟨q,hq⟩
      (open_ball p R) ⟨p,mem_ball hR⟩
    rw [pairRank,ite_eq_left hv] at he
    contradiction
  rw [pairRank,ite_eq_right hn,ite_eq_left (h.varies ho hu)]

lemma regular_ball (ha : ∀ p, AnalyticAt ℝ a p) (hb : ∀ p, AnalyticAt ℝ b p)
    (he : ∃ p, regular a b p) (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ p R, 0 < R ∧ ball p R ⊆ U ∧ ∀ q ∈ ball p R, regular a b q := by
  have ht (p) := anaTangent (ha p) (hb p)
  obtain ⟨p,hp,hr⟩ := present ht he ho hu
  have he' : IsOpen {q | regular a b q} := isOpen_iff_mem_nhds.mpr fun x hx =>
    (ht x).continuousAt.eventually_ne hx
  obtain ⟨R,hR,hi⟩ := Taylor.room (ho.inter he') (show p ∈ U ∩ {q | regular a b q} from ⟨hp,hr⟩)
  have hs := hi p (mem_ball hR)
  exact ⟨p,R,hR,fun _ hx => (hs hx).1,fun _ hx => (hs hx).2⟩

lemma Power.Profile.classify {k : ℕ} {F P Q T : Scalar}
    (h : Power.Profile k F P Q T) (ho : IsOpen U) (hc : IsPreconnected U) (hu : U.Nonempty)
    (hr : ∀ p ∈ U, regular Power.A (Power.B k F) p) :
    RankCase U Power.A (Power.B k F) (Power.C k F) (pairRank U Power.A (Power.B k F)) := by
  obtain ⟨p,hp⟩ := hu
  have ha : Present Power.A :=
    ⟨fun x => Reg.eigen_analytic isOpen_univ (Flows.Cubic.mode_A.onSet _) x (mem_univ _),
      ![0,1,0],by norm_num [Power.A,Flows.Cubic.A]⟩
  have hi := h.graph.independent (h.present_slope (hr _ hp)) ha ho ⟨p,hp⟩ hr
  exact ⟨⟨nonconstant ho hi.1,nonconstant ho hi.2.1,nonconstant ho hi.2.2⟩,hi,
    (active_rank (h.graph.triple_iff.mpr hr) ho hc hi.1).symm⟩

end Heat.Helmholtz.Witness
