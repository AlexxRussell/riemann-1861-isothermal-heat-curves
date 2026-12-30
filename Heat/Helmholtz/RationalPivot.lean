module

public import Heat.Helmholtz.RationalProfile

@[expose] public section

/-! Four coordinates suffice to recover a full profile jet. Use a pivot that works even where either intercept entry vanishes. -/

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

variable {X : Collection p}

variable {F G : ℕ → ℕ → Batch p}

variable {σ : Ω → ℝ}

def pivot (X : Collection p) (F : ℕ → ℕ → Batch p) :=
  2*X.D 0 0*F 2 0 - X.C 0 0*F 1 1

lemma Collection.pivot (X : Collection p) :
    Good (readAt p) (X.C 0 0^2 + (2*X.D 0 0)^2) := by
  intro x he
  have hr := X.resultant x
  simp only [map_sub,map_add,map_mul,map_pow,map_ofNat] at he hr
  have hc : readAt p x (X.C 0 0) = 0 := by nlinarith [sq_nonneg (readAt p x (X.D 0 0))]
  have hd : readAt p x (X.D 0 0) = 0 := by nlinarith [sq_nonneg (readAt p x (X.C 0 0))]
  simp [hc,hd] at hr

structure Marked (s : I → Batch p) (X : Collection p) (F : ℕ → ℕ → Batch p) (σ : Ω → ℝ) : Prop where
  rate : Known (readAt p) s (const p σ)
  value : Known (readAt p) s (F 0 0)
  first : Known (readAt p) s (F 1 0)
  second : Known (readAt p) s (F 0 1)
  last : Known (readAt p) s (pivot X F)

lemma Marked.prefix (h : Marked s X F σ) (m : Mode X F σ) (r : Visible s 4 X) :
    Prefix s 2 F := by
  have hC := r.C 0 0 (by decide)
  have hD := Known.two.mul (r.D 0 0 (by decide))
  have hd := (hC.pow 2).add (hD.pow 2)
  have h₁ : Known (readAt p) s (X.C 0 0 * F 2 0 + 2*X.D 0 0*F 1 1) := by
    have ht := m.pencil.1
    simp only [contract_at,zero_mul,add_zero,zero_add] at ht
    rw [ht]
    exact (h.rate.mul h.value).sub ((h.first.mul (jet_lap r.left)).add
      (h.second.mul (jet_lap r.right)))
  have hx : Known (readAt p) s (F 2 0) := by
    apply hd.cancel X.pivot
    convert (hC.mul h₁).add (hD.mul h.last) using 1
    unfold pivot
    ring
  have hy : Known (readAt p) s (F 1 1) := by
    apply hd.cancel X.pivot
    convert (hD.mul h₁).sub (hC.mul h.last) using 1
    unfold pivot
    ring
  have hz : Known (readAt p) s (F 0 2) := by
    have ht := m.pencil.2
    simp only [contract_at,one_mul,zero_add] at ht
    rw [eq_neg_of_add_eq_zero_right ht]
    exact (((r.U 0 0 (by decide)).mul hx).add ((Known.two.mul (r.V 0 0 (by decide))).mul hy)).neg
  intro i j hij
  have hi : i ≤ 2 := by omega
  have hj : j ≤ 2 := by omega
  interval_cases i <;> interval_cases j <;> first | exact h.value | exact h.first | exact h.second | exact hx | exact hy | exact hz | omega

end Heat.Helmholtz.Rational
