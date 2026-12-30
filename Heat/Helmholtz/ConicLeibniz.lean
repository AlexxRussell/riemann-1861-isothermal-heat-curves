module

public import Heat.Helmholtz.ConicSymbol

@[expose] public section

/-! The one-dimensional product formula for jets along a complex direction. -/

noncomputable section
namespace Heat.Helmholtz.Conic
open Flows Real Matrix Set Filter
open scoped Topology ContDiff


open Null (germs diff rep const diff_add diff_sub diff_neg diff_mul diff_const value comm zero_iff eq_iff)
open Line


variable {p : Point}

abbrev SeqC := ℕ → ℂ

def nextC (x : SeqC) : SeqC := fun n => x (n+1)

def leib : ℕ → SeqC → SeqC → ℂ
  | 0, x, y => x 0 * y 0
  | k+1, x, y => leib k (nextC x) y + leib k x (nextC y)

lemma leib_comm (k : ℕ) (x y : SeqC) : leib k x y = leib k y x := by
  induction k generalizing x y with
  | zero => rw [leib,leib,mul_comm]
  | succ k ih => rw [leib,leib,ih (nextC x),ih x,add_comm]

lemma leib_sumL (k : ℕ) (w : Direction) (x : Fin 3 → SeqC) (y : SeqC) :
    leib k (fun n => ∑ j, x j n * w j) y = ∑ j, leib k (x j) y * w j := by
  induction k generalizing x y with
  | zero =>
    simp only [leib,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  | succ k ih =>
    rw [leib]
    change leib k (fun n => ∑ j, nextC (x j) n * w j) y + _ = _
    rw [ih,ih,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [leib,add_mul]

lemma leib_sumR (k : ℕ) (w : Direction) (x : SeqC) (y : Fin 3 → SeqC) :
    leib k x (fun n => ∑ j, y j n * w j) = ∑ j, leib k x (y j) * w j := by
  rw [leib_comm,leib_sumL]
  exact Finset.sum_congr rfl fun j _ => by rw [leib_comm]

def jets (w : Direction) (f : germs p) : SeqC := fun n => J w n f

def vectorJets (w : Direction) (V : Fin 3 → germs p) : SeqC := fun n => alongC w n V

lemma J_add (w : Direction) (k : ℕ) (f g : germs p) :
    J w k (f+g) = J w k f + J w k g := by
  induction k generalizing f g with
  | zero => exact ev_add f g
  | succ k ih => simp only [J,diff_add,ih,add_mul,Finset.sum_add_distrib]

lemma J_neg (w : Direction) (k : ℕ) (f : germs p) :
    J w k (-f) = -J w k f := by
  induction k generalizing f with
  | zero => simp [J,ev]
  | succ k ih => simp only [J,diff_neg,ih,neg_mul,Finset.sum_neg_distrib]

lemma J_mul (w : Direction) (k : ℕ) (f g : germs p) :
    J w k (f*g) = leib k (jets w f) (jets w g) := by
  induction k generalizing f g with
  | zero => exact ev_mul f g
  | succ k ih =>
    have hs (h : germs p) : nextC (jets w h) =
        fun n => ∑ i, jets w (diff (axis i) h) n * w i := by
      funext n
      rw [nextC,jets,J]
      rfl
    rw [J,leib,hs,hs,leib_sumL,leib_sumR,←Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [diff_mul,J_add,ih,ih,add_mul]

lemma alongC_smul (w : Direction) (k : ℕ) (f : germs p) (V : Fin 3 → germs p) :
    alongC w k (f • V) = leib k (jets w f) (vectorJets w V) := by
  simp only [alongC,Pi.smul_apply,smul_eq_mul,J_mul]
  exact (leib_sumR k w (jets w f) (fun j => jets w (V j))).symm

lemma alongC_neg (w : Direction) (k : ℕ) (V : Fin 3 → germs p) :
    alongC w k (-V) = -alongC w k V := by
  simp only [alongC,Pi.neg_apply,J_neg,neg_mul,Finset.sum_neg_distrib]

lemma J_succ (w : Direction) (k : ℕ) (f : germs p) :
    J w (k+1) f = alongC w k (Line.grad f) := by rw [J]; rfl

end Heat.Helmholtz.Conic
