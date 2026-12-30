module

public import Heat.Helmholtz.RationalBochner

@[expose] public section

/-! Along the normal direction the rows and their contractions are constant. The remaining parameter has nonzero derivative. -/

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

def Fixed (X : Collection p) (f : Batch p) := walk (normal X) f = 0

lemma Fixed.add (hf : Fixed X f) (hg : Fixed X g) : Fixed X (f+g) := by
  rw [Fixed,walk_add,hf,hg,add_zero]

lemma Fixed.mul (hf : Fixed X f) (hg : Fixed X g) : Fixed X (f*g) := by
  rw [Fixed,walk_mul,hf,hg,mul_zero,zero_mul,add_zero]

lemma fixed_zero : Fixed X 0 := by simp [Fixed,walk,vector,dotProduct,d_zero]

lemma fixed_one : Fixed X 1 := by simp [Fixed,walk,vector,dotProduct,d_one]

lemma fixed_two : Fixed X 2 := by simp [Fixed,walk,vector,dotProduct,d_two]

lemma Chart.fixed (hf : Chart X.a X.b F) (l r : ℕ) : Fixed X (F l r) := by
  have hh : vector (F l r) = F (l+1) r • vector X.a + F l (r+1) • vector X.b :=
    funext (hf l r)
  rw [Fixed,walk,hh,dotProduct_add,dotProduct_smul,dotProduct_smul,normal,
    dotProduct_comm _ (vector X.a),dotProduct_comm _ (vector X.b),dot_self_cross,dot_cross_self,smul_zero,smul_zero,add_zero]

lemma Chart.contracts (hf : Chart X.a X.b F) (ha : Fixed X a) (hb : Fixed X b)
    (hc : Fixed X c) (l r : ℕ) : Fixed X (contract a b c F l r) :=
  ((ha.mul (hf.fixed _ _)).add ((fixed_two.mul hb).mul (hf.fixed _ _))).add
    (hc.mul (hf.fixed _ _))

lemma Collection.rate (X : Collection p) : Good (readAt p) (walk (normal X) (gram X.b X.b)) := by
  intro x
  change Line.evaluate (p x) (walk (normal X) (gram X.b X.b) x) ≠ 0
  have ht : walk (normal X) (gram X.b X.b) x = Umbilic.walk (X.model x).field (X.model x).t := by
    rw [←normal_value]
    simp only [walk,vector,d,dotProduct,Finset.sum_apply,Pi.mul_apply,gram_value]
    rfl
  rw [ht]
  exact ((X.system x).rate.map (Line.evaluate (p x))).ne_zero

end Heat.Helmholtz.Rational
