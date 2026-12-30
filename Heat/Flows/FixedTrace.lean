module

public import Heat.Flows.FiniteSpatial

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fixed
open Snapshot Heat.Helmholtz Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {p d : Point} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {t s : ℝ}

/-- A physical lift of a nonzero direction on the label plane. Adding
a fibre tangent to d has no effect on any basic solution. -/
def direction (a b : Scalar) (p d : Point) :=
  gradient a p ⬝ᵥ d ≠ 0 ∨ gradient b p ⬝ᵥ d ≠ 0

def value (u : ℝ → Scalar) (p d : Point) (t : ℝ) := gradient (u t) p ⬝ᵥ d

def signal (u : ℝ → Scalar) (I : Set ℝ) (p d : Point) : I → ℝ :=
  fun t => value u p d t

def traces (B : Set Point) (E : Point → Point → Prop) (I : Set ℝ) (p d : Point) :=
  Submodule.span ℝ (signalFamily B E I p d)
where
  signalFamily (B : Set Point) (E : Point → Point → Prop) (I : Set ℝ) (p d : Point) :=
    {f : I → ℝ | ∃ u, solves B E I u ∧ signal u I p d = f}

lemma trace_mem (h : solves B E I u) (p d : Point) : signal u I p d ∈ traces B E I p d :=
  Submodule.subset_span ⟨u,h,rfl⟩

lemma dual_pair {v w : Point} (h : v ⨯₃ w ≠ 0) :
    ∃ d e : Point, v ⬝ᵥ d ≠ 0 ∧ w ⬝ᵥ d = 0 ∧ v ⬝ᵥ e = 0 ∧ w ⬝ᵥ e ≠ 0 := by
  have hn : (v ⨯₃ w) ⬝ᵥ (v ⨯₃ w) ≠ 0 := mt dotProduct_self_eq_zero.mp h
  refine ⟨w ⨯₃ (v ⨯₃ w),(v ⨯₃ w) ⨯₃ v,?_,dot_self_cross _ _,dot_cross_self _ _,?_⟩
  · rw [triple_product_permutation,triple_product_permutation]
    exact hn
  rw [triple_product_permutation]
  exact hn

lemma has_value (h : Chart B a b) (hp : p ∈ B) (hu : ClassicalOn B I u)
    (hb : ∀ t ∈ I, basicOnArcs a b B (u t)) (ht : t ∈ I) :
    ∃ r s : ℝ, ∀ d, value u p d t = r*(gradient a p ⬝ᵥ d)+s*(gradient b p ⬝ᵥ d) := by
  obtain ⟨r,s,he⟩ := h.gradient_arc (fun _ hx => (hu.heat t ht _ hx).1) (hb t ht) hp
  exact ⟨r,s,fun d => by rw [value,he _ (mem_arc _ _ hp),add_dotProduct,smul_dotProduct,
    smul_dotProduct,smul_eq_mul,smul_eq_mul]⟩

lemma effective (h : Chart B a b) (hp : p ∈ B) (hu : ClassicalOn B I u)
    (hb : ∀ t ∈ I, basicOnArcs a b B (u t)) (ht : t ∈ I)
    (hn : value u p d t ≠ 0) : direction a b p d := by
  obtain ⟨r,s,he⟩ := has_value h hp hu hb ht
  by_contra h'
  unfold direction at h'
  push Not at h'
  exact hn (by simp [he d,h'.1,h'.2])

lemma value_deriv (ho : IsOpen B) (hi : IsOpen I) (hu : ClassicalOn B I u)
    (hp : p ∈ B) (ht : t ∈ I) (d : Point) :
    HasDerivAt (value u p d) (value (timeLap u) p d t) t := by
  obtain ⟨a,b,hh,F,hF,he⟩ := window_solution ho hi hu ht hp
  have hd (i : Fin 3) : HasDerivAt (fun r => coordinate i (u r) p)
      (coordinate i (timeLap u t) p) t :=
    (he.partial hF.1 hF.lap.1 i).deriv (hF.partial i) (hF.lap.partial i) hh
  unfold value
  simp only [dot₃,gradient]
  exact (((hd 0).mul_const (d 0)).fun_add ((hd 1).mul_const (d 1))).fun_add
    ((hd 2).mul_const (d 2))

end Fixed
end Heat.Flows
