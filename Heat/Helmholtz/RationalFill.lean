module

public import Heat.Helmholtz.RationalHessian

@[expose] public section

/-! Fill both Hessians by inverting the symbol on vectors tangent to the normal planes. -/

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

lemma hess_fill (h : Visible s n X) (hf : Jet s 1 f) (hv : Tangent s (normal X))
    (ha : Known (readAt p) s (hess f (vector X.a) (vector X.a)))
    (hb : Known (readAt p) s (hess f (vector X.a) (vector X.b)))
    (hc : Known (readAt p) s (hess f (vector X.b) (vector X.b))) :
    Jet s 2 f := by
  have fill {L M : Fin 3 → Batch p} (ha : Known (readAt p) s (hess f L (vector X.a)))
      (hb : Known (readAt p) s (hess f L (vector X.b)))
      (hl : ∀ i, Known (readAt p) s (L i)) (hm : ∀ i, Known (readAt p) s (M i)) :
      Known (readAt p) s (hess f L M) := by
    have ht := hess_normal hf hv hl
    rw [hess_symm] at ht
    exact Known.span h.left.vector h.right.vector X.good ha hb ht hm
  have full {L M : Fin 3 → Batch p} (hl : ∀ i, Known (readAt p) s (L i))
      (hm : ∀ i, Known (readAt p) s (M i)) :
      Known (readAt p) s (hess f L M) := by
    refine fill ?_ ?_ hl hm
    · rw [hess_symm]; exact fill ha hb h.left.vector hl
    rw [hess_symm]
    exact fill (by rw [hess_symm];exact hb) hc h.right.vector hl
  have axis (i j : Fin 3) : Known (readAt p) s ((Pi.single i 1 : Fin 3 → Batch p) j) := by
    by_cases h : j = i
    · rw [h,Pi.single_eq_same];exact Known.one
    rw [Pi.single_eq_of_ne h]
    exact Known.zero
  refine ⟨hf.base,fun i => ⟨hf.vector i,fun j => ?_⟩⟩
  have ht := full (axis j) (axis i)
  rw [hess,dotProduct_single_one,walk,single_one_dotProduct] at ht
  exact ht

end Heat.Helmholtz.Rational
