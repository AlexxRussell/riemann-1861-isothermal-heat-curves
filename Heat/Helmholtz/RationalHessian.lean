module

public import Heat.Helmholtz.RationalHorizontal

@[expose] public section

/-! Recover an entire second jet from the horizontal contractions and the derivative along the normal. -/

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

def hess (f : Batch p) (L M : Fin 3 → Batch p) := (fun i => walk L (d i f)) ⬝ᵥ M

lemma hess_symm (f : Batch p) (L M : Fin 3 → Batch p) : hess f L M = hess f M L := by
  simp only [hess,walk,vector,dotProduct,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [d_comm i j]
  ring

lemma hess_value (f : Batch p) (L M : Fin 3 → Batch p) (x : Ω) :
    hess f L M x = Umbilic.H (f x) (fun i => L i x) (fun i => M i x) := by
  simp only [hess,walk,vector,d,Umbilic.H,Umbilic.transport,Umbilic.walk,
    dotProduct,Finset.sum_apply,Pi.mul_apply]

lemma normal_value (X : Collection p) (x : Ω) :
    (fun i => normal X i x) = (X.model x).field := by
  funext i
  fin_cases i <;> rfl

lemma Collection.good (X : Collection p) : Good (readAt p) (normal X ⬝ᵥ normal X) := by
  intro x
  change Line.evaluate (p x) ((normal X ⬝ᵥ normal X) x) ≠ 0
  have ht : (normal X ⬝ᵥ normal X) x = (X.model x).field ⬝ᵥ (X.model x).field := by
    rw [←normal_value]
    simp only [dotProduct,Finset.sum_apply,Pi.mul_apply]
  rw [ht]
  exact ((X.system x).frame.regular.map (Line.evaluate (p x))).ne_zero

lemma Collection.resultant (X : Collection p) : Good (readAt p)
    (X.C 0 0^2-4*X.C 0 0*X.D 0 0*X.V 0 0+4*X.D 0 0^2*X.U 0 0) := by
  intro x
  change Line.evaluate (p x) ((X.C 0 0^2-4*X.C 0 0*X.D 0 0*X.V 0 0+4*X.D 0 0^2*X.U 0 0 : Batch p) x) ≠ 0
  simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Pi.mul_apply,Pi.ofNat_apply]
  exact ((X.system x).frame.resultant.map (Line.evaluate (p x))).ne_zero

lemma Collection.metric (X : Collection p) (f : Batch p) :
    gram X.b X.b*hess f (vector X.a) (vector X.a) -
      2*(X.D 0 0+gram X.b X.b*X.V 0 0)*hess f (vector X.a) (vector X.b) +
      (X.C 0 0+gram X.b X.b*X.U 0 0)*hess f (vector X.b) (vector X.b) =
      (normal X ⬝ᵥ normal X)*lap f - hess f (normal X) (normal X) := by
  rw [←X.square,←X.mixed]
  funext x
  simp only [Pi.add_apply,Pi.sub_apply,Pi.mul_apply,Pi.ofNat_apply,hess_value,gram_value,
    normal_value,dotProduct,Finset.sum_apply]
  exact Recovery.metric_trace (f x) (Line.grad (X.a x)) (Line.grad (X.b x))

lemma Jet.vector (hf : Jet s (n+1) f) (i : Fin 3) :
    Known (readAt p) s (Rational.vector f i) := (hf.lower i).base

lemma Visible.normal (h : Visible s n X) (i : Fin 3) : Known (readAt p) s (Rational.normal X i) :=
  Known.cross h.left.vector h.right.vector i

lemma hess_normal (hf : Jet s 1 f) (hv : Tangent s (normal X))
    (hl : ∀ i, Known (readAt p) s (L i)) :
    Known (readAt p) s (hess f (normal X) L) :=
  Known.dot (fun i => (hf.vector i).walk_of hv) hl

lemma Visible.trace (h : Visible s n X) (hf : Jet s 1 f) (hv : Tangent s (Rational.normal X))
    (hl : Known (readAt p) s (lap f)) : Known (readAt p) s
    (gram X.b X.b*hess f (vector X.a) (vector X.a) -
      2*(X.D 0 0+gram X.b X.b*X.V 0 0)*hess f (vector X.a) (vector X.b) +
      (X.C 0 0+gram X.b X.b*X.U 0 0)*hess f (vector X.b) (vector X.b)) := by
  rw [X.metric]
  exact ((Known.dot h.normal h.normal).mul hl).sub (hess_normal hf hv h.normal)

end Heat.Helmholtz.Rational
