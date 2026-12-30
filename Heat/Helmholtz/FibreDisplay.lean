module

public import Heat.Helmholtz.FibreOrdinary

@[expose] public section

/-! Represent finite Cartesian jet tables by scalar functions on the entire ambient space. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Fibre
open Null (germs)
open Line (evaluate)
open Realize (Compatible ringAt)
open Ray (data data_succ readings keep_known)
variable {Ω : Type*} {I J : Type} {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {f g : Batch p} {n m : ℕ} {l : Fin 3}

variable {T : Point → Set ℝ} {o : Point} {G : Scalar} {z : ℝ}

open Null (atPoint diff)
variable {A B C : Scalar} {U V W : germs o}

def Shows (A : Scalar) (U : germs o) := ∃ h : AnalyticAt ℝ A o, Null.atPoint h = U

lemma Shows.here (h : Shows A U) : evaluate o U = A o := by
  obtain ⟨ha,rfl⟩ := h
  rfl

lemma Shows.plus (h : Shows A U) (k : Shows B V) : Shows (A+B) (U+V) := by
  obtain ⟨ha,rfl⟩ := h
  obtain ⟨hb,rfl⟩ := k
  exact ⟨ha.add hb,rfl⟩

lemma Shows.minus (h : Shows A U) (k : Shows B V) : Shows (A-B) (U-V) := by
  obtain ⟨ha,rfl⟩ := h
  obtain ⟨hb,rfl⟩ := k
  exact ⟨ha.sub hb,rfl⟩

lemma Shows.times (h : Shows A U) (k : Shows B V) : Shows (A*B) (U*V) := by
  obtain ⟨ha,rfl⟩ := h
  obtain ⟨hb,rfl⟩ := k
  exact ⟨ha.mul hb,rfl⟩

lemma Shows.constant (z : ℝ) : Shows (o:=o) (fun _ => z) (Null.const o z) :=
  ⟨analyticAt_const,rfl⟩

lemma Shows.step (h : Shows A U) (i : Fin 3) :
    Shows (Helmholtz.D (axis i) A) (diff (axis i) U) := by
  obtain ⟨ha,rfl⟩ := h
  exact ⟨anaD ha _,rfl⟩

lemma Shows.repeated (h : Shows A U) (i : Fin 3) (n : ℕ) :
    Shows ((Helmholtz.D (axis i))^[n] A) ((diff (axis i))^[n] U) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ih.step i

lemma Shows.polynomial {A : I → Scalar} {U : I → germs o}
    (h : ∀ i, Shows (A i) (U i)) (q : Poly I) : Shows (applyAt A q) (applyAt U q) := by
  induction q using MvPolynomial.induction_on with
  | C j =>
    rw [applyAt_C,applyAt_C]
    have he : (j : Scalar) = (fun _ => (j:ℝ)) := by ext; simp
    rw [he,←map_intCast (Null.const o) j]
    exact Shows.constant _
  | add f g hf hg => rw [map_add,map_add];exact hf.plus hg
  | mul_X f j hf => rw [map_mul,map_mul,applyAt_X,applyAt_X];exact hf.times (h j)

end Fibre

end Heat.Helmholtz.Rational
