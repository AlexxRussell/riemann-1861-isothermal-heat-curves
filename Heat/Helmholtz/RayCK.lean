module

public import Heat.Helmholtz.RayFirst

@[expose] public section

/-! The Cauchy majorant theorem for a polynomial first-order quasilinear system with commuting spatial derivatives. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Cauchy
open Realize (Space bound bound_conv bound_pos conv conv_succ conv_zero)
variable {p : Fin 3} {m n k : ℕ} {C D M B T : ℝ}
  {A I : Type*} [CommRing A] {s : I → A} {a b : A} {E : Space A}


def Along (E : Space A) (p : Fin 3) (s : I → A) (M B : ℝ) :=
  ∀ i n, ‖E.χ (E.word (List.replicate n p) (s i))‖ ≤ bound M B n

lemma repeated (p : Fin 3) (T : ℝ) (n : ℕ) : scale p T (List.replicate n p) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,scale,rate,ih]

theorem Law.majorize [Fintype I] (h : Law E p s) (hM : 1 ≤ M) (hB : 1 ≤ B)
    (ha : Along E p s M B) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ n i, Major E p T n M B (s i) := by
  have hd (q : Fin 3 × I) := first_bound (h q.1 q.2) (zero_le_one.trans hM)
  choose C hC hd using hd
  let T := 1+∑ q, C q
  obtain ⟨hT,ht⟩ := Realize.total C hC
  refine ⟨T,hT,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro i w hw
    by_cases hw' : ∀ j ∈ w, j = p
    · have he := List.eq_replicate_length.mpr hw'
      rw [he,repeated,List.length_replicate,one_mul]
      exact ha i _
    push Not at hw'
    obtain ⟨j,hj,hjp⟩ := hw'
    have he := List.perm_cons_erase hj
    rw [perm_cost p he,cost,toll,ite_eq_right hjp] at hw
    rw [E.word_perm he,perm_scale p T he,he.length_eq,Space.word,List.length_cons,scale,
      rate,ite_eq_right hjp]
    let v := w.erase j
    have he' := hd (j,i) (cost p v) B T hB (zero_le_one.trans hT)
      (ih (cost p v + 1) (by unfold v;omega)) v le_rfl
    apply he'.trans
    have h₁ : C (j,i) ≤ T*M := (ht _).trans
      (le_mul_of_one_le_right (zero_le_one.trans hT) hM)
    have h₂ := scale_pos p (zero_le_one.trans hT) v
    have h₃ := (Realize.weight_pos (v.length+1)).le
    change scale p T v*bound (C (j,i)) B (v.length+1) ≤
      T*scale p T v*bound M B (v.length+1)
    unfold bound
    convert mul_le_mul_of_nonneg_right h₁
      (show 0 ≤ scale p T v * B^(v.length+1) * Realize.weight (v.length+1) by positivity)
      using 1 <;> ring

end Cauchy

end Heat.Helmholtz.Rational
