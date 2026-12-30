module

public import Heat.Helmholtz.WideWaveNonzero

@[expose] public section

/-! At a horizontal plus imaginary vertical direction, only the vertical variation of each coefficient enters the imaginary determinant. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace WideWave
open Null (germs)
open Line (evaluate vanish)
open Conic (RingC form_add form_zero form_C form_X deg_mul)
open Module (finrank)
open Polynomial
open scoped Polynomial
variable {p : Point} {P Q K : RingC} {u v : germs p} {n : ℕ}
open scoped Line
open Conic (coord coord_degree spot direction spot_mul Direction Isotropic alongC ray)
open Complex (I)
variable {A B V : Fin 3 → germs p} {u₀ v₀ : Point}
variable {a b c : Scalar} {B₀ : Set Point} {μ ν σ r : ℝ}
open Line (pack)
variable {w : Direction} {α β γ δ t : ℝ}

def Reads (w : Direction) (A : Fin 3 → germs p) (α β : ℝ) :=
  alongC w 0 A = (α : ℂ) ∧ (alongC w 1 A).im = β

def Changes (w : Direction) (t : ℝ) (a : germs p) := (Conic.J w 1 a).im = t * evaluate p a

lemma Changes.add (h : Changes w t u) (k : Changes w t v) :
    Changes w t (u+v) := by
  rw [Changes,Conic.J_add,map_add,Complex.add_im,h,k,mul_add]

lemma Reads.add (h : Reads w A α β) (k : Reads w B γ δ) :
    Reads w (A+B) (α+γ) (β+δ) := by
  have he (n : ℕ) : alongC w n (A+B) = alongC w n A + alongC w n B := by
    simp only [alongC,Pi.add_apply,Conic.J_add,add_mul,Finset.sum_add_distrib]
  rw [Reads,he,he,Complex.add_im,h.1,k.1,h.2,k.2,Complex.ofReal_add]
  exact ⟨rfl,rfl⟩

lemma Reads.smul (h : Reads w A α β) (k : Changes w t v) :
    Reads w (v • A) (evaluate p v * α) (evaluate p v * (t * α + β)) := by
  have h₁ := h.1
  have h₂ := h.2
  unfold Changes at k
  rw [Reads,Conic.alongC_smul,Conic.alongC_smul]
  simp only [Conic.leib,Conic.jets,Conic.nextC,Conic.vectorJets,h₁,Complex.add_im,
    Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,h₂,k,Complex.ofReal_mul]
  constructor
  · rfl
  simp [Conic.J,Line.ev]
  ring

lemma grad_reads (ha : AnalyticAt ℝ a p) (hv : D v₀ a p = 0) (u₀ : Point) :
    Reads (ray u₀ v₀) (Line.grad (Null.atPoint ha))
      (D u₀ a p) (2 * D v₀ (D u₀ a) p) := by
  rw [Reads,←Conic.J_succ,←Conic.J_succ,Conic.first_ray,Conic.second_ray,Line.ell_at,Line.square_at]
  simp [Helmholtz.Symbol.line,Helmholtz.Symbol.square,hv]

end WideWave

end Heat.Helmholtz.Rational
