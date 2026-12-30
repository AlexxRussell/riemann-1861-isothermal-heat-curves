module

public import Heat.Helmholtz.RationalGate

@[expose] public section

/-! A direction tangent to the state equations differentiates any rational expression in the state. -/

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

variable {W : Fin 3 → Batch p}

def walk (W : Fin 3 → Batch p) (f : Batch p) : Batch p := W ⬝ᵥ vector f

lemma walk_add (W : Fin 3 → Batch p) (f g : Batch p) : walk W (f+g) = walk W f + walk W g := by
  simp only [walk,vector,dotProduct,d_add,mul_add,Finset.sum_add_distrib]

lemma walk_sub (W : Fin 3 → Batch p) (f g : Batch p) : walk W (f-g) = walk W f - walk W g := by
  simp only [walk,vector,dotProduct,d_sub,mul_sub,Finset.sum_sub_distrib]

lemma walk_mul (W : Fin 3 → Batch p) (f g : Batch p) : walk W (f*g) = walk W f*g+f*walk W g := by
  simp only [walk,vector,dotProduct,d_mul,Finset.sum_mul,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma walk_const (W : Fin 3 → Batch p) (μ : Ω → ℝ) : walk W (const p μ) = 0 := by
  simp only [walk,vector,dotProduct,d_const,mul_zero,Finset.sum_const_zero]

lemma walk_z (W : Fin 3 → Batch p) (n : ℤ) : walk W (n : Batch p) = 0 := by
  let D : Batch p →+ Batch p := {
    toFun := walk W
    map_zero' := by simp [walk,vector,dotProduct,d_zero]
    map_add' := walk_add W }
  have h₁ : D 1 = 0 := by
    have h := walk_mul W 1 1
    rw [one_mul,mul_one,one_mul] at h
    exact (add_eq_left.mp h.symm)
  change D _ = 0
  rw [←zsmul_one,map_zsmul,h₁,smul_zero]

def Tangent (s : I → Batch p) (W : Fin 3 → Batch p) :=
  ∀ i, Known (readAt p) s (walk W (s i))

lemma Tangent.poly (h : Tangent s W) (q : Poly I) :
    Known (readAt p) s (walk W (applyAt s q)) := by
  induction q using MvPolynomial.induction_on with
  | C n =>
    have he : applyAt s (MvPolynomial.C n) = (n : Batch p) := by
      simpa only [RingHom.comp_apply,Int.cast_id] using map_intCast ((applyAt s).comp MvPolynomial.C) n
    rw [he,walk_z]
    exact Known.zero
  | add f g hf hg => rw [map_add,walk_add];exact hf.add hg
  | mul_X f i hf =>
    rw [map_mul,applyAt_X,walk_mul]
    exact (hf.mul (Known.coord i)).add ((Known.poly f).mul (h i))

lemma Known.walk_of (hf : Known (readAt p) s f) (h : Tangent s W) :
    Known (readAt p) s (walk W f) := by
  obtain ⟨a,b,ha,hb⟩ := hf
  apply (Known.poly a).cancel ha
  rw [show applyAt s a * walk W f = walk W (applyAt s b) - walk W (applyAt s a)*f by
    rw [←hb,walk_mul,add_sub_cancel_left]]
  exact (h.poly b).sub ((h.poly a).mul ⟨a,b,ha,hb⟩)

def normal (X : Collection p) := vector X.a ⨯₃ vector X.b

end Heat.Helmholtz.Rational
