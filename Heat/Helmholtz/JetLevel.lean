module

public import Heat.Helmholtz.JetTrace

@[expose] public section

/-! All Cartesian derivatives inherit the triangular drift and the leading first derivative relation. -/

noncomputable section
namespace Heat.Helmholtz.ScalarJet
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

variable {p : Point} {S : System p} {u v : germs p} {n m k j : ℕ}


variable {ι : Type*} {C : Fin 3 → germs p} {D : germs p} {U V : ι → germs p}

structure Model (S : System p) (C : Fin 3 → germs p) (D : germs p) : Prop where
  identity : Err S 0 1 (S.g - terms C (Line.grad S.f) - D*S.X 2)
  speed : evaluate p S.W ≠ 0
  pivot : evaluate p D ≠ 0

structure Level (S : System p) (C : Fin 3 → germs p) (n : ℕ) (U V : ι → germs p) : Prop where
  drift : ∀ i, Line.lap (U i) = const p S.μ * U i + const p S.η * V i
  low : ∀ i, Err S n (n+2) (U i)
  lead : ∀ i, Err S n (n+2) (V i - terms C (Line.grad (U i)))

lemma Level.next (h : Level S C n U V) : Level S C (n+1) (expand U) (expand V) := by
  constructor
  · rintro ⟨i,j⟩
    simp only [expand,lap_diff,h.drift,diff_add,diff_mul,diff_const,zero_mul,zero_add]
  · rintro ⟨i,j⟩
    exact (h.low i).step (axis j)
  rintro ⟨i,j⟩
  have ha := (h.lead i).step (axis j)
  have hb : Err S (n+1) (n+3) (∑ k, diff (axis j) (C k) * Line.grad (U i) k) :=
    .sum fun k => .mul _ ((h.low i).step (axis k))
  apply (ha.add hb).same
  simp only [diff_sub,terms,diff_sum,diff_mul,Line.grad,expand,comm (axis j) (axis _),
    Finset.sum_add_distrib]
  ring

lemma Model.start (h : Model S C D) : Level S C 1 (Line.grad S.f) (Line.grad S.g) := by
  have h₀ : Level S C 0 (fun _ : Unit => S.f) (fun _ => S.g) := by
    refine ⟨fun _ => S.drift,fun _ => .f,fun _ => ?_⟩
    apply ((h.identity.up le_rfl (show 1 ≤ 2 from by decide)).add
      (Err.mul D (Err.profile (j := 2) le_rfl))).same
    ring
  exact ⟨fun i => h₀.next.drift ((),i),fun i => h₀.next.low ((),i),
    fun i => h₀.next.lead ((),i)⟩

end Heat.Helmholtz.ScalarJet
