module

public import Heat.Flows.SixNecessary
public import Heat.Flows.FiniteBound

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Six
open Bivariate Thermal FiniteHeat
open scoped ContDiff

variable {p : Labels} {F : Labels → ℝ}

namespace Pencil
variable (m : Pencil) {f : germs p}

variable {B : Set Point} {a b u : Scalar} {x : Point}


lemma lap (h : m.Chart B a b)
    (hf : ∀ y ∈ B, AnalyticAt ℝ F (pair a b y))
    (ha : ∀ y, ∀ hy : y ∈ B, m.allowed (Bivariate.atPoint (hf y hy))) :
    EqOn (laplacian (F ∘ pair a b)) (m.reduce F ∘ pair a b) B := by
  intro x hx
  obtain ⟨r,hr⟩ := h.image _ hx
  have ht := h.expression (a := F ∘ pair a b) hx (hf _ hx).contDiffAt EventuallyEq.rfl hr
  have he : m.constraint F (pair a b x) = 0 :=
    ((m.constraint_eq (hf _ hx)).mp (ha _ hx).1).self_of_nhds
  change laplacian _ x = m.reduce F _ + r * m.constraint F _ at ht
  rw [ht,he,mul_zero,add_zero]
  rfl

lemma iterate (hr : m.regular) (h : m.Chart B a b)
    (hf : ∀ y ∈ B, AnalyticAt ℝ F (pair a b y))
    (ha : ∀ y, ∀ hy : y ∈ B, m.allowed (Bivariate.atPoint (hf y hy))) (n : ℕ) :
    ∃ hg : ∀ y ∈ B, AnalyticAt ℝ (m.reduce^[n] F) (pair a b y),
      (∀ y, ∀ hy : y ∈ B, Bivariate.atPoint (hg y hy) =
        m.evolution^[n] (Bivariate.atPoint (hf y hy))) ∧
      (∀ y, ∀ hy : y ∈ B, m.allowed (Bivariate.atPoint (hg y hy))) ∧
      EqOn (laplacian^[n] (F ∘ pair a b)) (m.reduce^[n] F ∘ pair a b) B := by
  induction n with
  | zero => exact ⟨hf,fun _ _ => rfl,ha,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨hg,he,hg',hl⟩ := ih
    simp only [Function.iterate_succ_apply']
    refine ⟨fun y hy => m.reduce_analytic (hg y hy),?_,?_,?_⟩
    · intro y hy
      rw [m.reduce_eq (hg y hy),he y hy]
    · intro y hy
      rw [m.reduce_eq (hg y hy)]
      exact m.invariant hr (hg' y hy)
    intro y hy
    exact (lap_congr (hl.eventuallyEq_of_mem (h.dom.mem_nhds hy))).trans
      (m.lap h hg hg' hy)

lemma stable_family (hr : m.regular) (h : m.Chart B a b) (v : Coeff 6) :
    stable B (fibres a b) (m.poly v ∘ pair a b) := by
  intro n
  obtain ⟨hg,_,_,hl⟩ := m.iterate hr h (fun _ _ => m.analytic v _)
    (fun _ _ => (m.classification hr).mpr ⟨v,(m.germ v).symm⟩) n
  refine ⟨fun y hy => ((hg y hy).comp (m.pair_analytic h hy)).congr
    (hl.eventuallyEq_of_mem (h.dom.mem_nhds hy)).symm,?_⟩
  intro y hy z hz hyz
  exact (hl hy).trans ((congrArg (m.reduce^[n] (m.poly v)) hyz).trans (hl hz).symm)

end Pencil
end Six
end Heat.Flows
