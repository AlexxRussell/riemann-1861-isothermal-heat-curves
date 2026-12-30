module

public import Heat.Helmholtz.InverseRead

@[expose] public section

/-! Seventh spatial contact suffices to match all seven cofactor rank tests, including at projective infinity. -/

noncomputable section
namespace Heat.Helmholtz.Invertible
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs atPoint diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line hiding read

open ScalarJet (GA read lift solid cvanish)

open Conic Polynomial
open scoped Polynomial

open ScalarJet (c_parts lift_small c_lower c_zero c_divide c_product c_eval implicit critical)
variable {p : Point} {G H : Fin 3 → germs p} {s : Sheet G} {t : Sheet H}
  {f g m l a b : germs p} {n k d : ℕ} {A B : Bin p} {u v w : GA p} {z : ℂ}


variable {q : Direction}

lemma J_small (h : f ∈ vanish p k) (q : Direction) : J q k f = 0 := by
  induction k generalizing f with
  | zero => simp only [J,ev,Line.eval_zero h,Complex.ofReal_zero]
  | succ k ih =>
    rw [J]
    exact Finset.sum_eq_zero fun i _ => by rw [ih (lower h _),zero_mul]

lemma J_same (h : f-g ∈ vanish p k) (q : Direction) : J q k f = J q k g := by
  have he := J_small h q
  rw [sub_eq_add_neg,J_add,J_neg,←sub_eq_add_neg] at he
  exact sub_eq_zero.mp he

lemma cof_same (h : ∀ i, (H-G) i ∈ vanish p (n+1)) (i : Fin 3) :
    small n (cof G i - cof H i) := by
  have he (j) := grad_small (a' := H j) (a := G j) (n := n) (h j)
  fin_cases i
  · exact (he 1).delta (he 2)
  · exact (he 2).delta (he 0)
  exact (he 0).delta (he 1)

lemma symbol_same (h : ∀ i, (H-G) i ∈ vanish p (n+1)) (q : Direction) (hk : k ≤ n) :
    symbolC q G k = symbolC q H k := by
  funext i
  unfold symbolC alongC
  apply Finset.sum_congr rfl
  intro j _
  rw [J_same (f := cof G i j) (g := cof H i j) (restrict (cof_same h i j) hk)]

lemma Fails.same (h : Fails G q) (hh : ∀ i, (H-G) i ∈ vanish p n) (hn : 7 ≤ n) : Fails H q := by
  have hm (i) : (H-G) i ∈ vanish p (6+1) := restrict (hh i) hn
  intro i hi j hj k hk
  rw [detC,←symbol_same hm q hi,←symbol_same hm q hj,←symbol_same hm q hk]
  exact h i hi j hj k hk

lemma sign_J (b : Bool) (q : Direction) (f : germs p) :
    J (sign b q) 1 f = if b then star (J q 1 f) else J q 1 f := by
  cases b
  · rfl
  exact reflected_J _ _ _

lemma signed_coefficient (s : Sheet G) (t : Sheet H) (w : GA p) (b : Bool)
    (hm : t.m-s.m ∈ vanish p 1) (hl : t.l-s.l ∈ vanish p 1)
    (hh : ∀ i, (H-G) i ∈ vanish p 1) :
    let d := ev s.u * ev s.r - ev s.v ^ 2
    let V := sign b (direction (some (read p w)))
    read p (polarity p b (coeffA s t w)) = d * (-J V 1 (G 1)) ∧
    read p (polarity p b (coeffB s t w)) = d * J V 1 (G 0) := by
  obtain ⟨ha,hb⟩ := read_coefficient s t w hm hl hh
  cases b
  · exact ⟨ha,hb⟩
  change read p (star (coeffA s t w)) = _ ∧ read p (star (coeffB s t w)) = _
  rw [ScalarJet.read_star,ScalarJet.read_star,ha,hb]
  simp only [sign,ite_true,reflected_J,star_mul,star_sub,star_neg,star_pow,ev,
    Complex.star_def,Complex.conj_ofReal]
  constructor <;> ring

end Heat.Helmholtz.Invertible
