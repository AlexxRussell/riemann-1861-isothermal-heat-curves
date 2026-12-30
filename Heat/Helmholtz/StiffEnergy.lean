module

public import Heat.Helmholtz.StiffTrace

@[expose] public section

/-! Tracing the differentiated energy relation without introducing any chart denominators. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Stiff
open Null (germs diff diff_add diff_sub diff_mul diff_const)
open Line (evaluate vanish)
variable {o : Point} {F G r : germs o} {j k m n : ℕ}

open Ray (Sense Graded Steady)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p}

variable {D : Bundle p} {α : ℝ}


open Ray (trace_zero)
variable {A B : germs (p x)}

lemma residual (h : Visible s D k) (hv : Lead (readAt p) s u x v (D.X k) α)
    (hn : n ≤ 4) (he : 2 < n) (hj : 2+n+2 ≤ k)
    (hb : Graded s u x v 2 n D.b B) (hw : Graded s u x v 2 n D.W A) :
    Graded s u x v 2 n 0
      (signal (D.r x) k α 2 * D.W x + D.X 2 x * A - D.Q x * B) := by
  have h₀ := still_profile h hv (j:=0) hn le_rfl he (by omega)
  have h₁ := still_profile h hv (j:=1) hn le_rfl he (by omega)
  have h₂ := vertical h hv hn le_rfl he hj
  have hr := shrink (blank (u:=u) (x:=x) (v:=v) h) le_rfl hn he.le
  have hq : Graded s u x v 2 n D.Q 0 := by
    simpa only [sub_zero,Bundle.Q] using (const_grade h.delta).sub (silent_product (const_grade h.eta) h₁ he)
  have hg := (silent_product (const_grade h.sigma) h₀ he).sub
    (silent_product (silent_product (const_grade h.mu) hr he) h₁ he)
  have hs := (h₂.prod hw he).sub (hg.add (hq.prod hb he))
  rw [←D.energy,sub_self,sub_zero,zero_mul,zero_add,zero_add] at hs
  exact hs

lemma consequence (hv : Probe (readAt p) s u x v) (h : Graded s u x v 2 (n+2) 0 A) :
    A ∈ vanish (p x) (n+2) ∧ Line.lap A ∈ vanish (p x) (n+1) ∧
    Line.lap (Line.lap A) ∈ vanish (p x) n := by
  have hz : lap (0 : Batch p) = 0 := by simp only [lap_sum,d_zero,Finset.sum_const_zero]
  refine ⟨h.now.base hv Jet.zero,h.next.now.base hv ?_,h.next.next.now.base hv ?_⟩
  · rw [hz]
    exact Jet.zero
  rw [hz,hz]
  exact Jet.zero

end Stiff

end Heat.Helmholtz.Rational
