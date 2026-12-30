module

public import Heat.Helmholtz.RationalWeights

@[expose] public section

/-! Reading the homogeneous square and mixed equations after eliminating the basic terms. -/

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

open Recovery (linear traced RowsHold)

lemma Trace.compare (hv : Probe (readAt p) s u x v)
    (hf : Trace s u x v f H T) (hg : Trace s u x v g K U) (hc : Trace s u x v c 0 0)
    (he : f = c+g) :
    (∀ i j, H i j = K i j) ∧ (∀ i, T i = U i) := by
  have hk := hc.add hg
  rw [zero_add,zero_add,← he] at hk
  exact ⟨fun i j => hv.unique (hf.second i j) (hk.second i j),
    fun i => hv.unique (hf.third i) (hk.third i)⟩

lemma square_rows (hv : Probe (readAt p) s u x v)
    (ha : Cubic s u x v a A) (hb : Cubic s u x v b B)
    (hc : Trace s u x v c 0 0) (hf : Trace s u x v f 0 0)
    (he : gram a a = c + gram b b*f) :
    RowsHold (Line.grad (a x)) ((-f x) • Line.grad (b x)) A B := by
  obtain ⟨h₁,h₂⟩ := Trace.compare hv (ha.gram_trace ha) (hb.gram_weighted hb hf) hc he
  constructor
  · intro i j
    have hl : linear ((-f x) • Line.grad (b x)) B i j = -linear (f x • Line.grad (b x)) B i j := by
      simp only [neg_smul,linear,Pi.neg_apply,map_neg,neg_mul,Finset.sum_neg_distrib]
    rw [hl]
    linarith [h₁ i j]
  intro i
  have ht : traced ((-f x) • Line.grad (b x)) B i = -traced (f x • Line.grad (b x)) B i := by
    simp only [neg_smul,traced,Pi.neg_apply,Line.grad,Null.diff_neg,map_neg,neg_mul,
      Finset.sum_neg_distrib]
  rw [ht]
  linarith [h₂ i]

lemma mixed_rows (hv : Probe (readAt p) s u x v)
    (ha : Cubic s u x v a A) (hb : Cubic s u x v b B)
    (hc : Trace s u x v c 0 0) (hf : Trace s u x v f 0 0)
    (he : gram a b = c + gram b b*f) :
    RowsHold (Line.grad (b x)) (Line.grad (a x) - (2*f x) • Line.grad (b x)) A B := by
  obtain ⟨h₁,h₂⟩ := Trace.compare hv (ha.gram_trace hb) (hb.gram_weighted hb hf) hc he
  constructor
  · intro i j
    have hh := h₁ i j
    simp only [mul_smul,two_smul,linear,Pi.add_apply,Pi.sub_apply,map_sub,map_add,sub_mul,
      add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib] at hh ⊢
    linarith
  intro i
  have hh := h₂ i
  simp only [mul_smul,two_smul,traced,Pi.add_apply,Pi.sub_apply,Line.grad,Null.diff_add,
    Null.diff_sub,map_sub,map_add,sub_mul,add_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib] at hh ⊢
  linarith

end Heat.Helmholtz.Rational
