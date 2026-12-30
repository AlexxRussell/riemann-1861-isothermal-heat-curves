module

public import Heat.Helmholtz.MixedWaveBands

@[expose] public section

/-! Four readings suffice once the double trace is prescribed. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace MixedWave
open BiWave (Axis Fourth ray)
variable {N P Y : Point} {i j k l m : Axis}
  {R S : Axis → Point} {T U : Fourth} {t : ℝ}

variable {u : Fin 5 → ℝ}

lemma lower_kills {n : ℕ} {f : Fin (n+1) → ℝ} (a : Fin n) :
    (N ⨯₃ P) ⬝ᵥ (fun l => lower N P f l a) = 0 := by
  change _ ⬝ᵥ (f a.succ • N + f a.castSucc • P) = 0
  rw [dotProduct_add,dotProduct_smul,dotProduct_smul,dotProduct_comm _ N,
    dotProduct_comm _ P,dot_self_cross,dot_cross_self,smul_zero,smul_zero,zero_add]

lemma lower_killed {n : ℕ} {f : Axis → Fin (n+1) → ℝ}
    (h : ∀ a, Y ⬝ᵥ (fun i => f i a) = 0) (j : Axis) (a : Fin n) :
    Y ⬝ᵥ (fun i => lower N P (f i) j a) = 0 := by
  simp only [dotProduct] at h
  simp only [dotProduct,lower,mul_add,←mul_assoc,Finset.sum_add_distrib,
    ←Finset.sum_mul,h,zero_mul,zero_add]

lemma quartic_killed (h : ∀ a, Y ⬝ᵥ (fun i => one N P u i a) = 0) :
    (four N P u).Kills Y := by
  intro i j k
  have hs := symmetry N P u
  have he : four N P u i j k = fun l => four N P u l i j k := by
    funext l
    rw [hs.third,hs.second i j l,hs.first i l]
  rw [he]
  exact lower_killed (fun _ => lower_killed (fun _ => lower_killed h i _) j _) k 0

lemma quartic_free (hn : N ⨯₃ P ≠ 0)
    (he : ∀ i j k l, four N P u i j k l = 0) (a : Fin 5) : u a = 0 := by
  apply lower_free hn _ a
  intro i b
  apply lower_free hn _ b
  intro j c
  apply lower_free hn _ c
  intro k d
  apply lower_free hn _ d
  intro l r
  have hr : r = 0 := by omega
  rw [hr]
  exact he i j k l

lemma quartic_zero (hn : N ⨯₃ P ≠ 0) (hy : (N ⨯₃ P) ⨯₃ Y ≠ 0)
    (hd : (four N P u).Double)
    (h : ∀ a, Y ⬝ᵥ (fun i => one N P u i a) = 0) :
    u = 0 :=
  funext (quartic_free hn (Fourth.zero (symmetry _ _ _) hd
    (fun _ _ _ => lower_kills 0) (quartic_killed h) hy))

end MixedWave

end Heat.Helmholtz.Rational
