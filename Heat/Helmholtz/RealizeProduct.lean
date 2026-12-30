module

public import Heat.Helmholtz.RealizeRing

@[expose] public section

/-! Bound every spatial derivative of a product by the binomial convolution of the two majorants. -/

noncomputable section
namespace Heat.Helmholtz.Rational
open Flows Matrix Set Filter
open scoped Topology ContDiff

namespace Realize
open Finset

variable {m n k : ℕ} {C B D M : ℝ}

variable {A I : Type*} [CommRing A] {s : I → A} {a b : A}

variable {E : Space A}

def Growth (E : Space A) (N : ℕ) (a : A) (U : ℕ → ℝ) :=
  ∀ w : List (Fin 3), w.length ≤ N → ‖E.χ (E.word w a)‖ ≤ U w.length

variable {U V : ℕ → ℝ}

lemma Growth.down (h : Growth E (n+1) a U) : Growth E n a U :=
  fun w hw => h w (Nat.le_succ_of_le hw)

lemma Growth.lower (h : Growth E (n+1) a U) (i : Fin 3) :
    Growth E n (E.D i a) (fun k => U (k+1)) :=
  fun w hw => h (i::w) (Nat.succ_le_succ hw)

lemma Growth.mul (ha : Growth E n a U) (hb : Growth E n b V) :
    Growth E n (a*b) (fun k => conv k U V) := by
  intro w
  change w.length ≤ n → ‖E.χ (E.word w (a*b))‖ ≤ conv w.length U V
  induction w generalizing a b U V n with
  | nil =>
    intro _
    rw [Space.word,List.length_nil,conv_zero,map_mul,norm_mul]
    exact mul_le_mul (ha [] (Nat.zero_le _)) (hb [] (Nat.zero_le _)) (norm_nonneg _)
      ((norm_nonneg _).trans (ha [] (Nat.zero_le _)))
  | cons i w ih =>
    intro hw
    cases n with
    | zero => simp at hw
    | succ n =>
      have ht : w.length ≤ n := Nat.le_of_succ_le_succ hw
      rw [Space.word,List.length_cons,conv_succ,E.mul,E.word_add,map_add]
      exact (norm_add_le _ _).trans (add_le_add
        (ih (ha.lower i) hb.down ht) (ih ha.down (hb.lower i) ht))

abbrev Bounded (E : Space A) (N : ℕ) (C B : ℝ) (a : A) := Growth E N a (bound C B)

lemma Bounded.product (ha : Bounded E n C B a) (hb : Bounded E n D B b)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (hB : 0 ≤ B) : Bounded E n (4*C*D) B (a*b) :=
  fun w hw => (Growth.mul ha hb w hw).trans (bound_conv hC hD hB _)

lemma Bounded.add (ha : Bounded E n C B a) (hb : Bounded E n D B b) :
    Bounded E n (C+D) B (a+b) := by
  intro w hw
  rw [E.word_add,map_add]
  apply (norm_add_le _ _).trans
  convert add_le_add (ha w hw) (hb w hw) using 1
  unfold bound
  ring

end Realize

end Heat.Helmholtz.Rational
