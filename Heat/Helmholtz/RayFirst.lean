module

public import Heat.Helmholtz.RayComparison

@[expose] public section

/-! Quasilinear expressions with a single linear slot for an axial derivative. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Cauchy
open Realize (Space bound bound_conv bound_pos conv conv_succ conv_zero)
variable {p : Fin 3} {m n k : ℕ} {C D M B T : ℝ}
  {A I : Type*} [CommRing A] {s : I → A} {a b : A} {E : Space A}


inductive First (s r : I → A) : A → Prop where
  | poly (q : Poly I) : First s r (applyAt s q)
  | axial (i : I) : First s r (r i)
  | add {a b : A} : First s r a → First s r b → First s r (a+b)
  | mul (q : Poly I) {b : A} : First s r b → First s r (applyAt s q * b)

def Law (E : Space A) (p : Fin 3) (s : I → A) :=
  ∀ (j : Fin 3) (i : I), First s (E.D p ∘ s) (E.D j (s i))

lemma first_bound (h : First s (E.D p ∘ s) a) (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (B T : ℝ), 1 ≤ B → 0 ≤ T →
      (∀ i, Major E p T (N+1) M B (s i)) → Shifted E p T N C B a := by
  induction h with
  | poly q =>
    obtain ⟨C,hC,hp⟩ := polynomial s E p hM q
    refine ⟨3*C,by positivity,fun n B T hB hT hh => ?_⟩
    exact Major.shift (hp n B T (zero_le_one.trans hB) hT
      (fun i => (hh i).le (Nat.le_succ n))) hC hB hT
  | axial i =>
    refine ⟨M,hM,fun n B T _ _ hh => ?_⟩
    have he := (hh i).lower p (m:=n) (by simp [toll,Nat.add_comm])
    simpa only [Function.comp_apply,rate,ite_true,one_mul] using he
  | add _ _ ha hb =>
    obtain ⟨C,hC,ha⟩ := ha
    obtain ⟨D,hD,hb⟩ := hb
    exact ⟨C+D,add_nonneg hC hD,fun n B T hB hT h =>
      Shifted.add (ha n B T hB hT h) (hb n B T hB hT h)⟩
  | mul q _ hb =>
    obtain ⟨C,hC,hp⟩ := polynomial s E p hM q
    obtain ⟨D,hD,hb⟩ := hb
    refine ⟨4*C*D,by positivity,fun n B T hB hT h => ?_⟩
    exact Shifted.product (hp n B T (zero_le_one.trans hB) hT (fun i => (h i).le (Nat.le_succ _)))
      (hb n B T hB hT h) hC hD (zero_le_one.trans hB) hT

end Cauchy

end Heat.Helmholtz.Rational
