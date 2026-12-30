module

public import Heat.Helmholtz.Inhabited
public import Heat.Helmholtz.ChainRank

@[expose] public section

/-! Entire eigenfunctions with a graph relation. Global nondegeneracy can be checked on separate points. -/

noncomputable section
namespace Heat.Helmholtz.Witness
open Flows Real Matrix Set Filter
open scoped Topology ContDiff

variable {x p : Point} {U : Set Point} {μ ν σ : ℝ}
  {a b c u v f g : Scalar}

structure Graph (a b c u v : Scalar) (μ ν σ : ℝ) : Prop where
  distinct : μ ≠ ν ∧ μ ≠ σ ∧ ν ≠ σ
  first : Eigen a μ
  second : Eigen b ν
  third : Eigen c σ
  relation : ∀ x, gradient c x = u x • gradient a x + v x • gradient b x

lemma Graph.triple_iff (h : Graph a b c u v μ ν σ) :
    Triple U a b c μ ν σ ↔ ∀ x ∈ U, regular a b x := by
  constructor
  · intro ht x hx
    have hp := Taylor.positive_iff.mp (Taylor.plane_iff.mp (ht.rank x hx)).2
    rcases hp with hr|hr|hr
    · exact hr
    · intro hn
      apply hr
      rw [h.relation,map_add,map_smul,←cross_anticomm,hn,neg_zero,map_smul,cross_self,
        smul_zero,smul_zero,add_zero]
    intro hn
    apply regular_swap hr
    rw [h.relation,map_add,map_smul,cross_self,map_smul,hn,smul_zero,smul_zero,zero_add]
  intro hr
  exact ⟨h.distinct,h.first.onSet _,h.second.onSet _,h.third.onSet _,
    fun x hx => plane_of_regular (hr x hx) (h.relation x)⟩

structure Present (f : Scalar) : Prop where
  analytic : ∀ x, AnalyticAt ℝ f x
  nonzero : ∃ x, f x ≠ 0

lemma present {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M] {F : Point → M}
    (h : ∀ x, AnalyticAt ℝ F x) (hn : ∃ x, F x ≠ 0) (ho : IsOpen U) (hu : U.Nonempty) :
    HasNonzero U F := by
  obtain ⟨x,hx⟩ := hn
  obtain ⟨y,hy⟩ := hu
  by_contra he
  have hg : AnalyticOnNhd ℝ F univ := fun z _ => h z
  exact hx (hg.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_univ : Convex ℝ (univ : Set Point)).isPreconnected (mem_univ y)
    ((ho.eventually_mem hy).mono (zero_on he)) (mem_univ x))

structure Family (a b c : Scalar) (μ ν σ : ℝ) : Prop where
  graph : ∃ u v, Graph a b c u v μ ν σ ∧ Present u ∧ Present v
  variation : ∃ x, wedge a b x ≠ 0

lemma Family.varies (h : Family a b c μ ν σ) (ho : IsOpen U) (hu : U.Nonempty) :
    HasNonzero U (wedge a b) := by
  obtain ⟨u,v,hg,_⟩ := h.graph
  have ha := Reg.eigen_analytic isOpen_univ (hg.first.onSet univ)
  have hb := Reg.eigen_analytic isOpen_univ (hg.second.onSet univ)
  exact present (fun x => anaWedge (ha x (mem_univ x)) (hb x (mem_univ x))) h.variation ho hu

end Heat.Helmholtz.Witness
