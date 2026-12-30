module

public import Heat.Helmholtz.RationalReal

@[expose] public section

/-! Real descent for the elliptic branch. Pair the imaginary part with the root's imaginary part so that only its square needs a rational formula. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

open Null (germs)
open Recovery (Model Law System Cube Harmonic)

variable {Ω I : Type*} {p : Ω → Point}

variable {s : I → Batch p} {a b c f g h : Batch p} {n k : ℕ} {i j : Fin 3}

open Elliptic (Q emb G ev)

abbrev ComplexBatch (p : Ω → Point) := ∀ x, Q (p x)

def re (F : ComplexBatch p) : Batch p := fun x => (F x).re
def im (F : ComplexBatch p) : Batch p := fun x => (F x).im
def embB (f : Batch p) : ComplexBatch p := fun x => emb (p x) (f x)

structure Scale (s : I → Batch p) (n : ℕ) (w : Batch p) : Prop where
  unit : Good (readAt p) w
  square : Jet s n (w*w)

structure Clear (s : I → Batch p) (n : ℕ) (w : Batch p) (F : ComplexBatch p) : Prop where
  real : Jet s n (re F)
  imag : Jet s n (w*im F)

variable {w : Batch p} {F G' T : ComplexBatch p}

lemma Scale.le (h : Scale s n w) (hk : k ≤ n) : Scale s k w := ⟨h.unit,h.square.le hk⟩

lemma Clear.le (h : Clear s n w F) (hk : k ≤ n) : Clear s k w F :=
  ⟨h.real.le hk,h.imag.le hk⟩

lemma Clear.embed (w : Batch p) (hf : Jet s n f) : Clear s n w (embB f) := by
  refine ⟨hf,?_⟩
  rw [show im (embB f) = 0 from rfl,mul_zero]
  exact Jet.zero

lemma Clear.zero : Clear s n w 0 := by
  rw [show (0 : ComplexBatch p) = embB 0 by funext x; simp only [embB,Pi.zero_apply,map_zero]]
  exact Clear.embed w Jet.zero

lemma Clear.two : Clear s n w 2 := by
  rw [show (2 : ComplexBatch p) = embB 2 by
    funext x; simp only [embB,Pi.ofNat_apply,map_ofNat]]
  exact Clear.embed w Jet.two

lemma Clear.add (hf : Clear s n w F) (hg : Clear s n w G') : Clear s n w (F+G') := by
  refine ⟨hf.real.add hg.real,?_⟩
  rw [show im (F+G') = im F + im G' from rfl,mul_add]
  exact hf.imag.add hg.imag

lemma Clear.sub (hf : Clear s n w F) (hg : Clear s n w G') : Clear s n w (F-G') := by
  refine ⟨hf.real.sub hg.real,?_⟩
  rw [show im (F-G') = im F - im G' from rfl,mul_sub]
  exact hf.imag.sub hg.imag

lemma Clear.neg (hf : Clear s n w F) : Clear s n w (-F) := by
  rw [←zero_sub]
  exact Clear.zero.sub hf

end Heat.Helmholtz.Rational
