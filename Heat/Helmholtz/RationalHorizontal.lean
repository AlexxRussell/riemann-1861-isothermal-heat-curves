module

public import Heat.Helmholtz.RationalPrincipal

@[expose] public section

/-! The horizontal symbol over the ring of uniform rational expressions. The only denominator needed for this step is the resultant. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

variable {R Ω I : Type*} [CommRing R] {τ : Ω → R →+* ℝ} {s : I → R}

lemma Known.horizontal {c d u v t X Y Z A B C : R}
    (hc : Known τ s c) (hd : Known τ s d) (hu : Known τ s u)
    (hv : Known τ s v) (ht : Known τ s t)
    (hr : Good τ (c^2-4*c*d*v+4*d^2*u))
    (h₁ : Known τ s (t*X - 2*(d+t*v)*Y + (c+t*u)*Z))
    (h₂ : Known τ s (t*A - 2*(d+t*v)*B + (c+t*u)*C))
    (h₃ : Known τ s (X - u*B)) (h₄ : Known τ s (Y - u*C))
    (h₅ : Known τ s (A + Y - 2*v*B)) (h₆ : Known τ s (B + Z - 2*v*C)) :
    Known τ s X ∧ Known τ s Y ∧ Known τ s Z ∧
    Known τ s A ∧ Known τ s B ∧ Known τ s C := by
  have h4 : Known τ s 4 := by simpa using (Known.nat (s:=s) (τ:=τ) 4)
  have hR := ((hc.pow 2).sub (((h4.mul hc).mul hd).mul hv)).add ((h4.mul (hd.pow 2)).mul hu)
  have he : Known τ s (-c*B + 2*(c*v-d*u)*C) := by
    convert ((h₁.sub (ht.mul h₃)).add ((Known.two.mul (hd.add (ht.mul hv))).mul h₄)).sub
      ((hc.add (ht.mul hu)).mul h₆) using 1
    ring
  have hj : Known τ s (-2*d*B + c*C) := by
    convert (h₂.sub (ht.mul h₅)).add (ht.mul h₄) using 1
    ring
  have hC : Known τ s C := by
    apply hR.cancel hr
    convert (hc.mul hj).sub ((Known.two.mul hd).mul he) using 1
    ring
  have hB : Known τ s B := by
    apply hR.cancel hr
    convert ((Known.two.mul ((hc.mul hv).sub (hd.mul hu))).mul hj).sub (hc.mul he) using 1
    ring
  have hY : Known τ s Y := by simpa using h₄.add (hu.mul hC)
  refine ⟨?_,hY,?_,?_,hB,hC⟩
  · simpa using h₃.add (hu.mul hB)
  · simpa using (h₆.add ((Known.two.mul hv).mul hC)).sub hB
  simpa using (h₅.add ((Known.two.mul hv).mul hB)).sub hY

lemma Known.dot {A B : Fin 3 → R} (ha : ∀ i, Known τ s (A i)) (hb : ∀ i, Known τ s (B i)) :
    Known τ s (A ⬝ᵥ B) := Known.sum fun i => (ha i).mul (hb i)

lemma Known.cross {A B : Fin 3 → R} (ha : ∀ i, Known τ s (A i)) (hb : ∀ i, Known τ s (B i))
    (i : Fin 3) : Known τ s ((A ⨯₃ B) i) := by
  fin_cases i
  · exact ((ha 1).mul (hb 2)).sub ((ha 2).mul (hb 1))
  · exact ((ha 2).mul (hb 0)).sub ((ha 0).mul (hb 2))
  exact ((ha 0).mul (hb 1)).sub ((ha 1).mul (hb 0))

lemma Known.span {A B X Y : Fin 3 → R} (ha : ∀ i, Known τ s (A i))
    (hb : ∀ i, Known τ s (B i)) (hr : Good τ ((A ⨯₃ B) ⬝ᵥ (A ⨯₃ B)))
    (h₁ : Known τ s (X ⬝ᵥ A)) (h₂ : Known τ s (X ⬝ᵥ B)) (h₃ : Known τ s (X ⬝ᵥ (A ⨯₃ B)))
    (hy : ∀ i, Known τ s (Y i)) : Known τ s (X ⬝ᵥ Y) := by
  have ht := Known.cross ha hb
  apply (Known.dot ht ht).cancel hr
  rw [Recovery.metric_formula,dotProduct_comm A X,dotProduct_comm B X,dotProduct_comm _ X]
  exact (((h₃.mul (Known.dot ht hy)).add (((Known.dot hb hb).mul h₁).mul
    (Known.dot ha hy))).sub ((Known.dot ha hb).mul
      ((h₁.mul (Known.dot hb hy)).add (h₂.mul (Known.dot ha hy))))).add
      (((Known.dot ha ha).mul h₂).mul (Known.dot hb hy))

end Heat.Helmholtz.Rational
