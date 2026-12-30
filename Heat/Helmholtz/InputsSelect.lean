module

public import Heat.Helmholtz.InputsGeneration

@[expose] public section

/-! A separating collection of scalar observations on a space of dimension at most n has a separating n-tuple. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Parametric
open Null (germs)
open Line (evaluate)
open Realize (ringAt Compatible Send Transfer)
open Ray (Univariate)
open Heat.Helmholtz.Rational.Cauchy (First)
variable {Ω : Type} {I J K : Type} {p : Ω → Point} {a : K → Batch p}
  {x : Ω} {o : Point} {i l : Fin 3} {m n k : ℕ}

open MvPolynomial (pderiv)
open Fibre (pointAt sample)
open Ray (data data_succ keep_known)
variable {b : Fin n → K} {s : I → Batch p} {t : J → Batch p} {f : Batch p}

variable {Ω' Ω'' : Type} {ρ : Ω' → Ω}

open Module (finrank)
variable [Fintype J] {u : J → Batch p} {w : J → ℝ}

def variations (s : I → Batch p) (u : J → Batch p) (x : Ω) : Submodule ℝ (J → ℝ) where
  carrier := {v | Probe (readAt p) s u x v}
  zero_mem' := Ray.probe_zero
  add_mem' := by
    intro v w hv hw a ha
    have he := hv a ha
    have hf := hw a ha
    simp only [form,Pi.add_apply,mul_add,Finset.sum_add_distrib] at he hf ⊢
    rw [he,hf,zero_add]
  smul_mem' := by
    intro c v hv a ha
    have he := congrArg (c * ·) (hv a ha)
    simpa only [form,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_zero,mul_left_comm] using he

lemma mem_variations : w ∈ variations s u x ↔ Probe (readAt p) s u x w := Iff.rfl

def Sees (W : Submodule ℝ (J → ℝ)) (M : K → (J → ℝ) →ₗ[ℝ] ℝ) :=
  ∀ v ∈ W, (∀ k, M k v = 0) → v = 0

lemma choose_tests [Nonempty K] {W : Submodule ℝ (J → ℝ)} {M : K → (J → ℝ) →ₗ[ℝ] ℝ}
    (h : Sees W M) (hd : finrank ℝ W ≤ n) : ∃ b : Fin n → K, Sees W (M ∘ b) := by
  classical
  induction n generalizing W with
  | zero =>
    have he : W = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hd)
    subst W
    exact ⟨Fin.elim0,fun _ hv _ => hv⟩
  | succ n ih =>
    by_cases hz : W = ⊥
    · subst W
      exact ⟨fun _ => Classical.arbitrary K,fun _ hv _ => hv⟩
    obtain ⟨v,hv,hv'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
    obtain ⟨j,hj⟩ := not_forall.mp (mt (h v hv) hv')
    let W' := W ⊓ LinearMap.ker (M j)
    have hl : W' < W := lt_of_le_not_ge inf_le_left fun hw => hj (hw hv).2
    have ht := Submodule.finrank_lt_finrank_of_lt hl
    obtain ⟨b,hb⟩ := ih (W:=W') (fun w hw => h w hw.1) (by omega)
    refine ⟨Fin.cons j b,fun w hw he => hb w ⟨hw,?_⟩ (fun r => ?_)⟩
    · change M j w = 0
      simpa only [Function.comp_apply,Fin.cons_zero] using he 0
    simpa only [Function.comp_apply,Fin.cons_succ] using he r.succ

end Parametric

end Heat.Helmholtz.Rational
