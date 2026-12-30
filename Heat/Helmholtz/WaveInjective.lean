module

public import Heat.Helmholtz.WaveDerivative

@[expose] public section

/-! The homogeneous jet in any nonzero component fixes both real amplitudes. -/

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


lemma pure_imaginary (hw : Isotropic w) (he : ∀ i, (c*w i).re = 0) : c = 0 := by
  by_contra hn
  have hh : Isotropic (c • w) := by
    refine ⟨smul_ne_zero hn hw.1,?_⟩
    rw [smul_dotProduct,dotProduct_smul,hw.2,smul_zero,smul_zero]
  have hv : star (c • w) = -(c • w) := by
    funext i
    change star (c*w i) = -(c*w i)
    apply Complex.ext <;> simp only [Complex.star_def,conj_re,conj_im,neg_re,neg_im,he,neg_zero]
  exact star_pair hh (by rw [hv,neg_dotProduct,hh.2,neg_zero])

lemma model_unique (hw : Isotropic w)
    (he : model p w (n+1) c ∈ vanish p (n+1)) : c = 0 := by
  induction n generalizing c with
  | zero =>
    apply pure_imaginary hw
    intro i
    have hh := eval_zero (lower he (axis i))
    rw [model_diff,model,evaluate_const] at hh
    exact hh
  | succ n ih =>
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hw.1
    have hh := lower he (axis i)
    rw [model_diff] at hh
    exact (mul_eq_zero.mp (ih hh)).resolve_right hi

def packet (p : Point) (w : Direction) (n : ℕ) (V : Direction) :=
  fun i => model p w n (V i)

lemma model_trace (p : Point) (hw : Isotropic w) (n : ℕ) (c : ℂ) :
    TraceFree n (model p w (n+1) c) := by
  intro k _
  rw [model_harmonic p hw]
  exact (vanish p _).zero_mem

lemma packet_layer (p : Point) (hw : Isotropic w) (n : ℕ) (V : Direction) :
    Layer n (packet p w (n+1) V) :=
  ⟨fun _ => model_trace p hw n _,fun _ => model_vanish p w n _⟩

end Heat.Helmholtz.Wave
