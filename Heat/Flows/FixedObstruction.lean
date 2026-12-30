module

public import Heat.Flows.FixedSignal
public import Heat.Flows.Temporal

@[expose] public section

noncomputable section
namespace Heat.Flows
open Real Matrix Filter Set
open scoped Topology


namespace Fixed
open Snapshot Heat.Helmholtz Quadratic Thermal FiniteHeat

variable {B : Set Point} {I : Set ℝ} {a b : Scalar} {p d : Point} {u : ℝ → Scalar}
    {E : Point → Point → Prop} {t s : ℝ}

/-- Upper bounds on rank include the finiteness assertion. -/
def small (B : Set Point) (E : Point → Point → Prop) (I : Set ℝ) (p d : Point)
    (n : ℕ) : Prop :=
  FiniteDimensional ℝ (traces B E I p d) ∧ Module.finrank ℝ (traces B E I p d) ≤ n

def Z₀ (B : Set Point) (E : Point → Point → Prop) (I : Set ℝ) (a b : Scalar)
    (p d : Point) : Prop := direction a b p d ∧ traces B E I p d = ⊥

def B₁ (B : Set Point) (E : Point → Point → Prop) (I : Set ℝ) (a b : Scalar)
    (p : Point) : Prop := ∀ d, direction a b p d → small B E I p d 1

lemma modal (ho : IsOpen B) (hi : IsOpen I) (hc : IsPreconnected I) (hp : p ∈ B)
    (hu : solves B E I u) (h : small B E I p d 1) (ht : t ∈ I)
    (hn : value u p d t ≠ 0) :
    ∃ c r : ℝ, c ≠ 0 ∧ ∀ s ∈ I, value u p d s = c * exp (r*s) := by
  have hu' : signal u I p d ≠ 0 := fun he => hn (congrFun he ⟨t,ht⟩)
  let := h.1
  have hs : Submodule.span ℝ {signal u I p d} = traces B E I p d := by
    apply Submodule.eq_of_le_of_finrank_le
    · exact Submodule.span_le.mpr (singleton_subset_iff.mpr (trace_mem hu p d))
    rw [finrank_span_singleton hu']
    exact h.2
  have hd := trace_mem (hu.lap ho hi) p d
  rw [←hs,Submodule.mem_span_singleton] at hd
  obtain ⟨r,hr⟩ := hd
  have dh (s) (hs' : s ∈ I) : HasDerivAt (value u p d) (r * value u p d s) s :=
    (value_deriv ho hi hu.1 hp hs' d).congr_deriv (congrFun hr.symm ⟨s,hs'⟩)
  obtain ⟨c,hc'⟩ := exponential_ode hi hc ht dh
  exact ⟨c,r,fun he => hn (by rw [hc' t ht,he,zero_mul]),hc'⟩


/-- For the rank-one obstruction, the two-time test produces a
nonzero signal with a zero. Derivative stability of the solution
space would force that signal to be a single exponential. -/
theorem obstruction (h : Chart B a b) (hp : p ∈ B) (hi : IsOpen I)
    (hc : IsPreconnected I) (hu : solves B E I u)
    (hb : ∀ t ∈ I, basicOnArcs a b B (u t))
    (hh : (∃ d, Z₀ B E I a b p d) ∨ B₁ B E I a b p) : ¬ Spanning u I p := by
  intro hs
  rcases hh with ⟨d,hd,he⟩|h₁
  · obtain ⟨t,ht,hn⟩ := (spanning_iff h hp hu.1 hb).mp hs d hd
    have hm := trace_mem hu p d
    rw [he,Submodule.mem_bot] at hm
    exact hn (congrFun hm ⟨t,ht⟩)
  obtain ⟨t,ht,s,hs',hr⟩ := spanning_pair hs
  obtain ⟨d,_,hd,hz,_,_⟩ := dual_pair hr
  obtain ⟨c,r,hn,he⟩ := modal h.dom hi hc hp hu
    (h₁ d (effective h hp hu.1 hb ht hd)) ht hd
  exact mul_ne_zero hn (exp_ne_zero (r*s)) ((he s hs').symm.trans hz)

theorem whole_obstruction (h : Chart B a b) (hp : p ∈ B) (hi : IsOpen I)
    (hc : IsPreconnected I)
    (hh : (∃ d, Z₀ B (fibres a b) I a b p d) ∨ B₁ B (fibres a b) I a b p)
    (hu : solves B (fibres a b) I u) : ¬ Spanning u I p :=
  obstruction h hp hi hc hu (fun t ht => on_components (hu.2 t ht)) hh

end Fixed
end Heat.Flows
