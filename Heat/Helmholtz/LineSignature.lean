module

public import Heat.Helmholtz.LineFrame

@[expose] public section

/-! The surviving complex symbol on the harmonic quotient of a spatial jet. -/

noncomputable section
namespace Heat.Helmholtz.Line
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)


open Complex

variable {u v t p : Point} {f g : germs p} {q μ : ℝ} {n : ℕ}

def leg (u v w : Point) : ℂ := ((w ⬝ᵥ u:ℝ):ℂ) + I * ((w ⬝ᵥ v:ℝ):ℂ)

def sig (u v : Point) : ℕ → germs p → ℂ
  | 0, f => (evaluate p (diff u f) : ℂ) - I*(evaluate p (diff v f) : ℂ)
  | n+1, f => sig u v n (diff u f)

lemma sig_add (u v : Point) (n : ℕ) (f g : germs p) :
    sig u v n (f+g) = sig u v n f + sig u v n g := by
  induction n generalizing f g with
  | zero =>
    simp only [sig,diff_add,map_add,ofReal_add]
    ring
  | succ n ih => rw [sig,diff_add,ih,sig,sig]

lemma sig_zero (u v : Point) (h : f ∈ vanish p (n+1)) : sig u v n f = 0 := by
  induction n generalizing f with
  | zero => simp [sig,eval_zero (lower h u),eval_zero (lower h v)]
  | succ n ih => exact ih (lower h u)

lemma sig_mul (u v : Point) (f : germs p) (hg : g ∈ vanish p n) :
    sig u v n (f*g) = (evaluate p f : ℂ) * sig u v n g := by
  induction n generalizing g with
  | zero =>
    simp only [sig,diff_mul,map_add,map_mul,ofReal_add,ofReal_mul,eval_zero hg,ofReal_zero]
    ring
  | succ n ih =>
    rw [sig,diff_mul,sig_add,sig_zero u v ((vanish _ _).mul_mem_left _ hg),zero_add,ih (lower hg u),sig]

def sigHom (u v : Point) (n : ℕ) : germs p →+ ℂ where
  toFun := sig u v n
  map_zero' := sig_zero u v (vanish _ _).zero_mem
  map_add' := sig_add u v n

lemma sig_sum {ι : Type*} [Fintype ι] (u v : Point) (n : ℕ) (F : ι → germs p) :
    sig u v n (∑ i, F i) = ∑ i, sig u v n (F i) :=
  map_sum (sigHom u v n) F _

end Heat.Helmholtz.Line
