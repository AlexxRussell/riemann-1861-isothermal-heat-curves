module

public import Heat.Helmholtz.JetLevel

@[expose] public section

/-! Leading symbols of spatial traces and profile traces. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

variable {p : Point} {S : System p} {u v : germs p} {n m k j : ℕ}


variable {ι : Type*} {C : Fin 3 → germs p} {D : germs p} {U V : ι → germs p}

def advance (η : ℝ) (C : Fin 3 → germs p) (A : ι → germs p) (i : ι × Fin 3) :=
  2*expand A i + const p η*A i.1*C i.2

lemma Level.trace [Fintype ι] (h : Level S C n U V) (A : ι → germs p) :
    Err S n (n+2) (Line.lap (terms A U) - terms (advance S.η C A) (expand U)) := by
  simp only [terms,Line.lap_sum,Fintype.sum_prod_type,←Finset.sum_sub_distrib]
  apply Err.sum
  intro i
  rw [trace_mul,h.drift]
  apply (((h.low i).mul (Line.lap (A i) + A i * const p S.μ)).add
    ((h.lead i).mul (A i * const p S.η))).same
  simp only [terms,expand,advance,Line.grad,Fin.sum_univ_three]
  ring

lemma trace_weight (S : System p) (j : ℕ) (D : germs p) :
    Err S 1 (j+1) (Line.lap (D*S.X j) - (D*S.W)*S.X (j+2)) := by
  rw [trace_mul]
  have hx : Err S 1 (j+1) (S.X j) := Err.profile (Nat.le_succ j)
  have hd : Err S 1 (j+1) (∑ i, 2*Line.grad D i*Line.grad (S.X j) i) :=
    .sum fun i => .mul _ ((Err.profile (S := S) (n := 0) (m := j) le_rfl).step (axis i))
  apply (((hx.mul (Line.lap D)).add ((trace_profile S j).mul D)).add hd).same
  ring

lemma Level.prolong [Fintype ι] (h : Level S C (n+1) U V)
    (A : ι → germs p) (hj : n+2 ≤ j) (H : Err S n (j-1) (terms A U + D*S.X j)) :
    Err S (n+1) (j+1) (terms (advance S.η C A) (expand U) + (D*S.W)*S.X (j+2)) := by
  have h₁ := H.trace.up (i := n+1) (j := j+1) le_rfl (by omega)
  have h₂ := (h.trace A).up (i := n+1) (j := j+1) le_rfl (by omega)
  have h₃ := (trace_weight S j D).up (i := n+1) (by omega) le_rfl
  apply ((h₁.sub h₂).sub h₃).same
  rw [Line.lap_add]
  ring

def quad (η : ℝ) (C : Fin 3 → germs p) := advance η C C

def cubic (η : ℝ) (C : Fin 3 → germs p) := advance η C (quad η C)

lemma Model.trace1 (h : Model S C D) :
    Err S 1 3 (terms (quad S.η C) (expand (Line.grad S.f)) + (D*S.W)*S.X 4) := by
  have hg : Err S 1 3 (Line.lap S.g) := by rw [S.wave]; exact Err.mul _ (Err.g le_rfl)
  apply (((hg.sub h.identity.trace).sub (h.start.trace C)).sub (trace_weight S 2 D)).same
  rw [trace_sub,trace_sub,quad]
  ring

lemma Model.trace2 (h : Model S C D) :
    Err S 2 5 (terms (cubic S.η C) (expand (expand (Line.grad S.f))) + (D*S.W*S.W)*S.X 6) :=
  h.start.next.prolong _ (j := 4) (by decide) h.trace1

lemma Model.trace3 (h : Model S C D) : Err S 4 7 ((D*S.W*S.W*S.W)*S.X 8) := by
  have he := h.start.next.next.prolong _ (j := 6) (by decide) h.trace2
  have h₁ : Err S 4 7 (terms (advance S.η C (cubic S.η C))
      (expand (expand (expand (Line.grad S.f))))) :=
    .sum fun i => .mul _ ((h.start.next.next.next.low i).up le_rfl (by decide))
  exact ((he.up (by decide) le_rfl).sub h₁).same (add_sub_cancel_left _ _)

end Heat.Helmholtz.ScalarJet
