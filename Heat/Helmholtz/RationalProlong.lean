module

public import Heat.Helmholtz.RationalFill

@[expose] public section

/-! The two principal relations determine both Hessians under the differentiated drift equations. -/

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

variable {L M W : Fin 3 → Batch p}

lemma Principal.first_row (h : Visible s 1 X) (hp : Principal s 1 X f g)
    (hf : Jet s 1 f) (hg : Jet s 1 g) (hl : ∀ i, Known (readAt p) s (L i)) :
    Known (readAt p) s (hess f (vector X.a) L - X.U 0 0*hess g (vector X.b) L) := by
  have ht := Known.dot (fun i => (hp.lower h h.left h.right hf hg i).left.base) hl
  simpa only [hess,walk,gram,dotProduct,sub_mul,mul_assoc,Finset.sum_sub_distrib,
    ← Finset.mul_sum] using ht

lemma Principal.second_row (h : Visible s 1 X) (hp : Principal s 1 X f g)
    (hf : Jet s 1 f) (hg : Jet s 1 g) (hl : ∀ i, Known (readAt p) s (L i)) :
    Known (readAt p) s (hess g (vector X.a) L + hess f (vector X.b) L -
      2*X.V 0 0*hess g (vector X.b) L) := by
  have ht := Known.dot (fun i => (hp.lower h h.left h.right hf hg i).right.base) hl
  simpa only [hess,walk,gram,dotProduct,sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,← Finset.mul_sum] using ht

theorem Principal.prolong (hp : Principal s 1 X f g) (h : Visible s 1 X)
    (hv : Tangent s (normal X)) (hf : Jet s 1 f) (hg : Jet s 1 g)
    (hl : Known (readAt p) s (lap f)) (hk : Known (readAt p) s (lap g)) :
    Jet s 2 f ∧ Jet s 2 g := by
  have he := hp.first_row h hf hg h.left.vector
  rw [hess_symm g] at he
  have hj := hp.second_row h hf hg h.left.vector
  rw [hess_symm f,hess_symm g (vector X.b)] at hj
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := Known.horizontal (h.C 0 0 (by decide)) (h.D 0 0 (by decide))
    (h.U 0 0 (by decide)) (h.V 0 0 (by decide)) (h.right.gram h.right).base X.resultant
    (h.trace hf hv hl) (h.trace hg hv hk) he (hp.first_row h hf hg h.right.vector) hj
    (hp.second_row h hf hg h.right.vector)
  exact ⟨hess_fill h hf hv h₁ h₂ h₃,hess_fill h hg hv h₄ h₅ h₆⟩

end Heat.Helmholtz.Rational
