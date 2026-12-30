module

public import Heat.Helmholtz.WaveInjective

@[expose] public section

/-! Complexification of the two real amplitudes and the homogeneous evaluation identity. -/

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


def signalValue (p : Point) (w : Direction) (n : ℕ) (P : RingC) (c : ℂ) :=
  form n (model p w n c) P

lemma signalValue_parts (p : Point) (w : Direction) (n : ℕ) (P : RingC) (c : ℂ) :
    signalValue p w n P c =
      (c.re : ℂ) * signalValue p w n P 1 + (c.im : ℂ) * signalValue p w n P I := by
  have he : c.re • (1:ℂ) + c.im • I = c := by simp [Complex.real_smul]
  unfold signalValue
  conv => lhs; rw [←he,model_add,model_smul,model_smul,form_add,form_smul,form_smul]
  simp only [Complex.real_smul]

def phase (p : Point) (w : Direction) (n : ℕ) (P : RingC) :=
  signalValue p w n P 1 - I * signalValue p w n P I

lemma phase_scalar (p : Point) (w : Direction) (n : ℕ) (P : RingC) (c : ℂ) :
    c * phase p w n P = signalValue p w n P c - I * signalValue p w n P (I*c) := by
  rw [phase,signalValue_parts _ _ _ _ c,signalValue_parts _ _ _ _ (I*c)]
  simp only [I_mul_re,I_mul_im,ofReal_neg]
  have h : c = c.re + c.im * I := (re_add_im c).symm
  conv => lhs; rw [h]
  linear_combination -c.im * signalValue p w n P I * I_sq

lemma twice (p : Point) (w : Direction) (n : ℕ) (P : RingC) (c : ℂ) :
    2 * form n (model p w n c) P =
      c * phase p w n P + star c * phase p (star w) n P := by
  have he : I * star c = star ((-1:ℝ) • (I*c)) := by simp
  rw [phase_scalar,phase_scalar,he]
  simp only [signalValue,model_star]
  rw [model_smul,form_smul,Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_one]
  ring

lemma phase_coord (p : Point) (hw : Isotropic w) (j : Fin 3) (hd : P.natDegree ≤ 2*n) :
    phase p w (n+1) (P * coord j) = w j * phase p w n P := by
  rw [phase,phase_scalar]
  simp only [signalValue,symbol (model_trace p hw _ _) _ hd,model_diff,one_mul]

end Heat.Helmholtz.Wave
