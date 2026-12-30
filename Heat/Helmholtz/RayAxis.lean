module

public import Heat.Helmholtz.RayRecover

@[expose] public section

/-! In the single-pair case two fixed scalar derivative slots read every complex amplitude at all orders. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Ray
open Null (germs)
open Line (evaluate vanish)
variable {Ω I J : Type*} [Fintype J] {p : Ω → Point} {s : I → Batch p} {u : J → Batch p}
  {x : Ω} {v : J → ℝ} {f g : Batch p} {F G : germs (p x)} {n m : ℕ}

open Null (diff diff_add diff_mul)
open scoped Line
open Line (smul_diff diff_sum)
open Wave (delta delta_diff delta_zero)

variable {A B : Fin 3 → Batch p} {U V : Fin 3 → germs (p x)}

variable {D : Source p} {w : Slot n → ℝ}

open Heat.Helmholtz.Invertible (Valid)
variable {S : ∀ x, Invertible.Sheet (readVec D.modes x)}

open Conic (RingC pairing direction Isotropic principal_degree adj transported
  restore_smul undo_deg zero_scale)
open Heat.Helmholtz.Invertible (extra sign extra_scale extra_bound Fails chosen)

open Conic (Direction)
variable {o : Point} {H : Fin 3 → germs o} {T : Invertible.Sheet H} {q V : Direction}


structure Readout where
  along : Fin 3
  side : Fin 3
  mode : Fin 3

def Picks (R : Readout) (q V : Direction) :=
  V R.mode ≠ 0 ∧ q R.along ≠ 0 ∧
  ∀ c : ℂ, (c*q R.along).re = 0 → (c*q R.side).re = 0 → c = 0

def Resolves (R : Readout) (H : Fin 3 → germs o) :=
  ∃ q V, Isotropic q ∧ Wave.SymbolKernel H q V ∧ Picks R q V

lemma two_slots (hq : Isotropic q) (hV : V ≠ 0) : ∃ R : Readout, Picks R q V := by
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hV
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hq.1
  change q i ≠ 0 at hi
  have he : ∃ j, (Complex.I / q i * q j).re ≠ 0 := by
    by_contra! hn
    exact div_ne_zero Complex.I_ne_zero hi (Wave.pure_imaginary hq hn)
  obtain ⟨j,hj⟩ := he
  refine ⟨⟨i,j,k⟩,hk,hi,?_⟩
  intro c
  change (c*q i).re = 0 → (c*q j).re = 0 → c = 0
  intro h₁ h₂
  let r := (c*q i).im
  have hf : c * q i = (r:ℂ) * Complex.I := by
    apply Complex.ext <;> simp [r,h₁]
  have hg : c = (r:ℂ) * (Complex.I / q i) := by rw [←mul_div_assoc,←hf,mul_div_cancel_right₀ _ hi]
  rw [hg,mul_assoc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h₂
  have hr := (mul_eq_zero.mp h₂).resolve_right hj
  rw [hg,hr,Complex.ofReal_zero,zero_mul]

lemma readout (hs : Valid T) (h : Wave.Single T) : ∃ R, Resolves R H := by
  obtain ⟨q,V,hq,hv,hk⟩ := h.kernel hs
  obtain ⟨R,hr⟩ := two_slots hq hv
  exact ⟨R,q,V,hq,hk,hr⟩

end Ray

end Heat.Helmholtz.Rational
