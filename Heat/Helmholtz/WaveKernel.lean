module

public import Heat.Helmholtz.WaveSpace

@[expose] public section

/-! A simple exceptional point has a nonzero common null kernel in the untransformed coordinates. -/

noncomputable section
namespace Heat.Helmholtz.Wave
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line

open Heat.Helmholtz.Invertible

open Conic Polynomial
open scoped Polynomial

open Complex
variable {p : Point} {n d : ℕ} {c z : ℂ} {w q : Direction} {P : RingC}
  {G : Fin 3 → germs p} {s : Invertible.Sheet G}


def sampleRow (z : ℂ) (W : Row) : Direction := fun i => (W i).eval z

lemma sample_minor (z : ℂ) (U V W : Row) :
    (minor U V W).eval z = (sampleRow z U ⨯₃ sampleRow z V) ⬝ᵥ sampleRow z W := by
  simp [minor_formula,sampleRow,dotProduct,Fin.sum_univ_three,cross_apply]
  ring

lemma sample_base (a z : ℂ) (G : Fin 3 → germs p) (k : ℕ) :
    sampleRow z (reciprocal a (Conic.roots G) k) = symbolC (pole a z) G k :=
  funext (eval_row a z k G)

lemma sample_extra (a z : ℂ) (G : Fin 3 → germs p) (q : Direction) :
    sampleRow z (vector a 8 (extra G q)) = additional G q (pole a z) := by
  rw [extra_turn]
  funext i
  obtain rfl|rfl|rfl : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  all_goals simp only [sampleRow,Matrix.cons_val,additional,eval_mul,eval_C,eval_pow,
    tilt_eval,Polynomial.eval_zero]

lemma exceptional_kernel {a : ℂ} (hs : Valid s) (hz : Exceptional a G z) :
    ∃ V ≠ (0 : Direction), SymbolKernel G (pole a z) V := by
  obtain ⟨i,hi⟩ := hz.site hs
  obtain ⟨U,hu,V,hv,he⟩ := hi.independent
  let K := sampleRow z U ⨯₃ sampleRow z V
  have hk : K ≠ 0 := by
    intro h
    apply he
    rw [sample_minor]
    exact (congrArg (· ⬝ᵥ sampleRow z (unit i)) h).trans (zero_dotProduct _)
  have hm (W : Row) (hw : W ∈ atlas a G) : K ⬝ᵥ sampleRow z W = 0 := by
    by_contra hn
    exact hz ⟨_,⟨_,hu,_,hv,_,hw,rfl⟩,(sample_minor z U V W).trans_ne hn⟩
  refine ⟨K,hk,?_,?_⟩
  · intro k hk
    rw [←sample_base]
    exact hm _ (atlas_base _ _ _ hk)
  intro q hq hf
  rw [←sample_extra]
  exact hm _ (atlas_extra _ hq hf)

end Heat.Helmholtz.Wave
