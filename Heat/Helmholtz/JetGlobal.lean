module

public import Heat.Helmholtz.JetGerms

@[expose] public section

/-! Finite scalar determination propagates to the entire ordered triple on a connected open set. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Cylinder (Spec Data)
variable {s : Spec} {p : Point} {r t : Scalar} {G H : ℝ → ℝ} {U B : Set Point}


variable {a b c d e f : Scalar}

def Chart (s : Spec) (a b c r : Scalar) (G : ℝ → ℝ) (p : Point) :=
  ∀ᶠ x in 𝓝 p, s.Represents a b c r G x

lemma Chart.solution (h : Chart s a b c r G p) : Solution s r G p :=
  h.mono fun _ hy => hy.1

lemma propagate (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (h : Triple B a b c s.μ s.ν s.σ) (h' : Triple B d e f s.μ s.ν s.σ)
    (ha : Chart s a b c r G p) (hb : Chart s d e f t H p)
    (he : Same s r t G H p) : EqOn d a B ∧ EqOn e b B ∧ EqOn f c B := by
  have hx (w z : Scalar) (μ : ℝ) (hw : EigenOn B w μ) (hz : EigenOn B z μ)
      (hh : w =ᶠ[𝓝 p] z) : EqOn w z B :=
    (Reg.eigen_analytic ho hw).eqOn_of_preconnected_of_eventuallyEq
      (Reg.eigen_analytic ho hz) hc hp hh
  obtain ⟨_,_,hl,hm,hr⟩ := he
  refine ⟨hx _ _ _ h'.first h.first ?_,hx _ _ _ h'.second h.second ?_,
    hx _ _ _ h'.third h.third ?_⟩
  · filter_upwards [ha,hb,hl] with y hy hz hv
    exact hz.2.1.trans (hv.trans hy.2.1.symm)
  · filter_upwards [ha,hb,hm] with y hy hz hv
    exact hz.2.2.1.trans (hv.trans hy.2.2.1.symm)
  filter_upwards [ha,hb,hr] with y hy hz hv
  exact hz.2.2.2.trans (hv.trans hy.2.2.2.symm)

theorem global (ho : IsOpen B) (hc : IsPreconnected B) (hp : p ∈ B)
    (h : Triple B a b c s.μ s.ν s.σ) (h' : Triple B d e f s.μ s.ν s.σ)
    (ha : Chart s a b c r G p) (hb : Chart s d e f t H p)
    (ht : ha.solution.field.Test) (hj : Agree r t G H p) :
    EqOn d a B ∧ EqOn e b B ∧ EqOn f c B :=
  propagate ho hc hp h h' ha hb (determined ha.solution hb.solution ht hj)

end Heat.Helmholtz.ScalarJet
