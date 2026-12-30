module

public import Heat.Helmholtz.MixedWaveLines

@[expose] public section

/-! Polarized pullback of a binary quartic, one slot at a time. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

variable {u : Fin 5 → ℝ}

def lower {n : ℕ} (N P : Point) (f : Fin (n+1) → ℝ) (i : Axis) (a : Fin n) :=
  f a.succ * N i + f a.castSucc * P i

lemma lower_comm {n : ℕ} (f : Fin (n+2) → ℝ) (i j : Axis) :
    lower N P (lower N P f i) j = lower N P (lower N P f j) i := by
  funext a
  simp only [lower,Fin.succ_castSucc]
  ring

def one (N P : Point) (u : Fin 5 → ℝ) := lower N P u

def two (N P : Point) (u : Fin 5 → ℝ) (i : Axis) := lower N P (one N P u i)

def three (N P : Point) (u : Fin 5 → ℝ) (i j : Axis) := lower N P (two N P u i j)

def four (N P : Point) (u : Fin 5 → ℝ) : Fourth :=
  fun i j k l => lower N P (three N P u i j k) l 0

lemma symmetry (N P : Point) (u : Fin 5 → ℝ) : (four N P u).Symmetric := by
  constructor
  · intro i j k l
    unfold four three two one
    rw [lower_comm u]
  · intro i j k l
    unfold four three two
    rw [lower_comm (one N P u i)]
  intro i j k l
  unfold four three
  rw [lower_comm (two N P u i j)]

lemma lower_free {n : ℕ} {f : Fin (n+2) → ℝ} (h : N ⨯₃ P ≠ 0)
    (he : ∀ i a, lower N P f i a = 0) (a : Fin (n+2)) : f a = 0 := by
  have hf (b : Fin (n+1)) : f b.succ = 0 ∧ f b.castSucc = 0 := by
    have hz : f b.succ • N + f b.castSucc • P = 0 := funext fun i => he i b
    have h₁ := congrArg (fun x : Point => x ⨯₃ P) hz
    have h₂ := congrArg (fun x : Point => N ⨯₃ x) hz
    simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,cross_self,
      smul_zero,zero_add,add_zero,map_zero,LinearMap.zero_apply,smul_eq_zero,h,or_false] at h₁ h₂
    exact ⟨h₁,h₂⟩
  exact Fin.cases (hf 0).2 (fun b => (hf b).1) a

end MixedWave

end Heat.Helmholtz.Rational
