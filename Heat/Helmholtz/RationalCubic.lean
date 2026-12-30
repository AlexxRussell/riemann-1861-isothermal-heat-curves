module

public import Heat.Helmholtz.RationalSeparate

@[expose] public section

/-! The binary resultant inverts each cubic block over the rational state. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

variable {J : Type*} [Fintype J] {u : J → Batch p} {x : Ω} {v : J → ℝ}
  {H K : Fin 3 → Fin 3 → ℝ} {T U : Fin 3 → ℝ} {A B : Cube}

variable {X : Collection p}

variable {F G : ℕ → ℕ → Batch p}

lemma cubic_block {c' d' u' v' : Batch p}
    (hc : Known (readAt p) s c') (hd : Known (readAt p) s d')
    (hu : Known (readAt p) s u') (hv : Known (readAt p) s v')
    (hr : Good (readAt p) (c'^2-4*c'*d'*v'+4*d'^2*u'))
    (hx : Known (readAt p) s (c'*f+2*d'*g)) (hy : Known (readAt p) s (c'*g+2*d'*a))
    (hz : Known (readAt p) s (u'*f+2*v'*g+a)) (hw : Known (readAt p) s (u'*g+2*v'*a+b)) :
    Known (readAt p) s f ∧ Known (readAt p) s g ∧ Known (readAt p) s a ∧ Known (readAt p) s b := by
  have h4 : Known (readAt p) s 4 := by simpa using (Known.nat (s:=s) (τ:=readAt p) 4)
  have hR := ((hc.pow 2).sub (((h4.mul hc).mul hd).mul hv)).add ((h4.mul (hd.pow 2)).mul hu)
  have hf : Known (readAt p) s f := by
    apply hR.cancel hr
    convert (((hc.sub ((h4.mul hd).mul hv)).mul hx).sub ((Known.two.mul hd).mul hy)).add
      ((h4.mul (hd.pow 2)).mul hz) using 1
    ring
  have hg : Known (readAt p) s g := by
    apply hR.cancel hr
    convert ((((Known.two.mul hd).mul hu).mul hx).add (hc.mul hy)).sub
      (((Known.two.mul hc).mul hd).mul hz) using 1
    ring
  have ha : Known (readAt p) s a := by
    simpa using hz.sub ((hu.mul hf).add ((Known.two.mul hv).mul hg))
  exact ⟨hf,hg,ha,by simpa using hw.sub ((hu.mul hg).add ((Known.two.mul hv).mul ha))⟩

lemma Visible.cubic_block (h : Visible s 4 X)
    (hc : Prefix s (n+1) (contract (X.C 0 0) (X.D 0 0) 0 F))
    (hd : Prefix s (n+1) (contract (X.U 0 0) (X.V 0 0) 1 F))
    (i j : ℕ) (he : i+j ≤ n) :
    Known (readAt p) s (F (i+3) j) ∧ Known (readAt p) s (F (i+2) (j+1)) ∧
    Known (readAt p) s (F (i+1) (j+2)) ∧ Known (readAt p) s (F i (j+3)) := by
  have h₁ := hc (i+1) j (by omega)
  have h₂ := hc i (j+1) (by omega)
  have h₃ := hd (i+1) j (by omega)
  have h₄ := hd i (j+1) (by omega)
  simp only [contract_at,zero_mul,one_mul,add_zero] at h₁ h₂ h₃ h₄
  exact Rational.cubic_block (h.C 0 0 (by decide)) (h.D 0 0 (by decide))
    (h.U 0 0 (by decide)) (h.V 0 0 (by decide)) X.resultant h₁ h₂ h₃ h₄

lemma Visible.cubic (h : Visible s 4 X) (hf : Prefix s 2 F)
    (hc : Prefix s (n+1) (contract (X.C 0 0) (X.D 0 0) 0 F))
    (hd : Prefix s (n+1) (contract (X.U 0 0) (X.V 0 0) 1 F)) :
    Prefix s (n+3) F := by
  intro i j hij
  rcases i with _|(_|(_|i))
  · rcases j with _|(_|(_|j))
    · exact hf _ _ (by omega)
    · exact hf _ _ (by omega)
    · exact hf _ _ (by omega)
    exact (h.cubic_block hc hd 0 j (by omega)).2.2.2
  · rcases j with _|(_|j)
    · exact hf _ _ (by omega)
    · exact hf _ _ (by omega)
    exact (h.cubic_block hc hd 0 j (by omega)).2.2.1
  · cases j with
    | zero => exact hf _ _ (by omega)
    | succ j => exact (h.cubic_block hc hd 0 j (by omega)).2.1
  exact (h.cubic_block hc hd i j (by omega)).1

end Heat.Helmholtz.Rational
